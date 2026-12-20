import SpectralEntropy
import SymmetricProbe

open Filter Polynomial
open scoped BigOperators

namespace ReflectionEntropy

noncomputable def blockCharpoly (a n z : ℕ) : Polynomial ℂ :=
  Polynomial.X ^ z * (∏ k : Fin (n+1),
    (Polynomial.X - Polynomial.C (blockEigenvalue a n k : ℂ)) ^ spectralMultiplicity a k)

/-- The polynomial factors give the padded enumeration, with no assumption on distinct roots. -/
theorem blockCharpoly_eq_prod (a n z : ℕ) :
    blockCharpoly a n z = (∏ i : SpectrumIndex a n z,
      (Polynomial.X - Polynomial.C (enumeratedBlockEigenvalue a n z i : ℂ))) := by
  rw [Fintype.prod_sum_type, Fintype.prod_sigma]
  simp [enumeratedBlockEigenvalue, blockCharpoly, mul_comm]

private theorem roots_prod_linear {ι : Type*} [Fintype ι] (eigenvalue : ι → ℝ) :
    (∏ i : ι, (Polynomial.X - Polynomial.C (eigenvalue i : ℂ))).roots =
      Finset.univ.val.map (fun i => (eigenvalue i : ℂ)) := by
  rw [← Finset.prod_map_val]
  simpa only [Multiset.map_map, Function.comp_apply] using
    Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map (fun i => (eigenvalue i : ℂ)))

private theorem productLinear_degree {ι : Type*} [Fintype ι] (eigenvalue : ι → ℝ) :
    (∏ i : ι, (Polynomial.X - Polynomial.C (eigenvalue i : ℂ))).natDegree = Fintype.card ι := by
  rw [Polynomial.natDegree_prod_of_monic Finset.univ _ (fun i _ => Polynomial.monic_X_sub_C _)]
  simp

/-- A block characteristic polynomial and trace one imply normalization of the finite weights. -/
theorem sum_candidateWeight_of_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (a n z : ℕ) (ht : A.trace = 1) (hc : A.charpoly = blockCharpoly a n z) :
    (∑ k ∈ Finset.range (n+1), candidateWeight a n k) = 1 := by
  have h := Matrix.trace_eq_sum_roots_charpoly A
  rw [ht, hc, blockCharpoly_eq_prod, roots_prod_linear, Finset.sum_map_val] at h
  rw [← sum_enumeratedBlockEigenvalue a n z]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  exact h.symm

private theorem block_fixed_dimension {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (a n z : ℕ) (hc : A.charpoly = blockCharpoly a n z) :
    Fintype.card ι = Fintype.card (SpectrumIndex a n z) := by
  have h := congrArg Polynomial.natDegree hc
  rw [Matrix.charpoly_natDegree_eq_dim, blockCharpoly_eq_prod, productLinear_degree] at h
  exact h

theorem named_entropy_of_blockCharpoly (d : ℕ) (hd : 3 ≤ d)
    (hBlocks : ∀ n : ℕ,
      ∃ z : ℕ, @Matrix.charpoly _ _ _ (Classical.decEq _) _ (ReflectionMeasure.density d n) =
        blockCharpoly (d-2) n z)
    (δ : ℝ) (hδ : 0 < δ) : ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      letI : DecidableEq (ReflectionMeasure.ProbeIndex d n) := Classical.decEq _
      ∃ eigenvalue : ReflectionMeasure.ProbeIndex d n → ℝ,
        (∀ i, 0 ≤ eigenvalue i) ∧
        (ReflectionMeasure.density d n).charpoly =
          (∏ i : ReflectionMeasure.ProbeIndex d n, (Polynomial.X - Polynomial.C (eigenvalue i : ℂ))) ∧
        2 * (1 - δ) * (Real.log (ReflectionMeasure.dimension d n : ℝ) / Real.log 2) ≤
          -(∑ i, eigenvalue i * (Real.log (eigenvalue i) / Real.log 2)) := by
  classical
  let z : ℕ → ℕ := fun n => (hBlocks n).choose
  have hc (n : ℕ) : @Matrix.charpoly _ _ _ (Classical.decEq _) _ (ReflectionMeasure.density d n) =
      blockCharpoly (d-2) n (z n) := (hBlocks n).choose_spec
  have hMass (n : ℕ) : (∑ k ∈ Finset.range (n+1), candidateWeight (d-2) n k) = 1 :=
    @sum_candidateWeight_of_charpoly _ _ (Classical.decEq _) _ _ _ _
      (ReflectionMeasure.density_trace (by omega : 0 < d)) (hc n)
  obtain ⟨N, hN, hS⟩ := eventual_enumeratedBlockEntropy (d-2) (by omega) z hMass δ hδ
  refine ⟨N,hN,?_⟩
  intro n hn
  let e : ReflectionMeasure.ProbeIndex d n ≃ SpectrumIndex (d-2) n (z n) :=
    Fintype.equivOfCardEq (@block_fixed_dimension _ _ (Classical.decEq _) _ _ _ _ (hc n))
  let values := fun i => enumeratedBlockEigenvalue (d-2) n (z n) (e i)
  refine ⟨values, fun i => enumeratedBlockEigenvalue_nonneg _ _ _ _, ?_, ?_⟩
  · rw [hc n, blockCharpoly_eq_prod]
    exact (e.prod_comp (fun i => Polynomial.X - Polynomial.C (enumeratedBlockEigenvalue (d-2) n (z n) i : ℂ))).symm
  · have h := hS n hn
    have hdim : candidateDimension (d-2) n = (ReflectionMeasure.dimension d n : ℝ) := by
      unfold candidateDimension ReflectionMeasure.dimension
      rw [show n+(d-2)+1=n+d-1 by omega, show d-2+1=d-1 by omega]
    have hleft : (1-δ)*probeEntropyScale (d-2) n =
        2*(1-δ)*(Real.log (ReflectionMeasure.dimension d n : ℝ)/Real.log 2) := by
      rw [probeEntropyScale, hdim]
      ring
    rw [hleft] at h
    simpa only [values, e.sum_comp (fun i => enumeratedBlockEigenvalue (d-2) n (z n) i *
      (Real.log (enumeratedBlockEigenvalue (d-2) n (z n) i)/Real.log 2))] using h

end ReflectionEntropy
