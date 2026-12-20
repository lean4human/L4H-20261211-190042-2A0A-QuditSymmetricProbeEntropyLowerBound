import SpectralSurprisal
import BulkEntropy

open Filter Set
open scoped Topology BigOperators

namespace ReflectionEntropy

abbrev SpectrumIndex (a n z : ℕ) := (Σ k : Fin (n+1), Fin (spectralMultiplicity a k)) ⊕ Fin z

noncomputable def enumeratedBlockEigenvalue (a n z : ℕ) : SpectrumIndex a n z → ℝ :=
  Sum.elim (fun i => blockEigenvalue a n i.1) (fun _ => 0)

theorem enumeratedBlockEigenvalue_nonneg (a n z : ℕ) (i : SpectrumIndex a n z) :
    0 ≤ enumeratedBlockEigenvalue a n z i := by
  cases i with
  | inl i => exact div_nonneg (candidateWeight_nonneg _ _ _) (by positivity)
  | inr _ => exact le_rfl

private theorem sum_blockEigenvalue_inner (a n k : ℕ) :
    (∑ _ : Fin (spectralMultiplicity a k), blockEigenvalue a n k) = candidateWeight a n k := by
  have h : (spectralMultiplicity a k : ℝ) ≠ 0 := by
    exact_mod_cast (spectralMultiplicity_pos a k).ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, blockEigenvalue]
  field_simp [h]

theorem sum_enumeratedBlockEigenvalue (a n z : ℕ) :
    (∑ i, enumeratedBlockEigenvalue a n z i) = ∑ k ∈ Finset.range (n+1), candidateWeight a n k := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [enumeratedBlockEigenvalue, Sum.elim_inl, Sum.elim_inr, sum_blockEigenvalue_inner,
    Finset.sum_const_zero, add_zero]
  exact Fin.sum_univ_eq_sum_range (candidateWeight a n) (n+1)

noncomputable def bandIndices (a n z : ℕ) (l u : ℝ) : Finset (SpectrumIndex a n z) := by
  classical
  exact Finset.univ.filter (fun i => i.elim (fun k => (k.1.val : ℝ)/n ∈ Icc l u) (fun _ => False))

private theorem sum_bandIndices (a n z : ℕ) (l u : ℝ) :
    (∑ i ∈ bandIndices a n z l u, enumeratedBlockEigenvalue a n z i) =
      spectrumBulk (candidateWeight a) n l u := by
  classical
  unfold bandIndices spectrumBulk
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sigma]
  change (∑ k : Fin (n+1), ∑ _ : Fin (spectralMultiplicity a k),
      @ite ℝ ((k.val : ℝ)/n ∈ Icc l u) (Classical.propDecidable _)
        (blockEigenvalue a n k) 0) +
      (∑ _ : Fin z, @ite ℝ False (Classical.propDecidable _) 0 0) = _
  have h (k : Fin (n+1)) :
      (∑ _ : Fin (spectralMultiplicity a k),
        @ite ℝ ((k.val : ℝ)/n ∈ Icc l u) (Classical.propDecidable _)
          (blockEigenvalue a n k) 0) =
      @ite ℝ ((k.val : ℝ)/n ∈ Icc l u) (Classical.propDecidable _)
        (candidateWeight a n k) 0 := by
    split_ifs
    · exact sum_blockEigenvalue_inner a n k
    · simp
  simp only [h, ite_self, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_filter]
  refine (Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    @ite ℝ ((k : ℝ)/n ∈ Icc l u) (Classical.propDecidable _) (candidateWeight a n k) 0) (n+1)).trans ?_
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : (k : ℝ)/n ∈ Icc l u <;> simp only [hk, ite_true, ite_false]

/-- The exact blocks, with any number of zero eigenvalues, satisfy the base-two entropy bound. -/
theorem eventual_enumeratedBlockEntropy (a : ℕ) (ha : 0 < a) (z : ℕ → ℕ)
    (hmass : ∀ n, (∑ k ∈ Finset.range (n+1), candidateWeight a n k) = 1) :
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      (1-δ)*probeEntropyScale a n ≤ -(∑ i : SpectrumIndex a n (z n),
        enumeratedBlockEigenvalue a n (z n) i *
          (Real.log (enumeratedBlockEigenvalue a n (z n) i) / Real.log 2)) := by
  apply eventual_entropy_ge_of_bulk (fun n => enumeratedBlockEigenvalue a n (z n))
    (probeEntropyScale a) (probeEntropyScale_nonneg a)
    (fun n => enumeratedBlockEigenvalue_nonneg a n (z n))
    (fun n => (sum_enumeratedBlockEigenvalue a n (z n)).trans (hmass n))
  intro ε hε
  let ε' := min ε 1
  have hε' : 0 < ε' := lt_min hε zero_lt_one
  have hε'₁ : ε' ≤ 1 := min_le_right _ _
  have hε'ε : ε' ≤ ε := min_le_left _ _
  obtain ⟨l,u,hl,hlu,hu,hMass⟩ := eventually_candidateSpectrumBulk_ge a ha hε'
  refine ⟨fun n => bandIndices a n (z n) l u, ?_⟩
  filter_upwards [hMass, eventually_blockSurprisal a ha hl hlu hu hε' hε'₁] with n hn hS
  constructor
  · rw [sum_bandIndices]
    exact (by linarith : 1-ε ≤ 1-ε').trans hn
  · intro i hi he
    classical
    unfold bandIndices at hi
    have h := (Finset.mem_filter.1 hi).2
    cases i with
    | inr j => exact False.elim h
    | inl k =>
      have hK : (k.1 : ℕ) ≤ n := Nat.lt_succ_iff.1 k.1.isLt
      have hle : (1-ε)*probeEntropyScale a n ≤ (1-ε')*probeEntropyScale a n :=
        mul_le_mul_of_nonneg_right (by linarith) (probeEntropyScale_nonneg a n)
      exact hle.trans (hS k.1 hK h he)

end ReflectionEntropy
