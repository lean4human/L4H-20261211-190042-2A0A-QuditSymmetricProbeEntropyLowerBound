import Mathlib

namespace ReflectionEntropy
open Filter

noncomputable def entropyTerm (t : ℝ) : ℝ :=
  -(t * (Real.log t / Real.log 2))

theorem entropyTerm_nonneg {t : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ entropyTerm t := by
  have hl : Real.log t ≤ 0 := Real.log_nonpos ht h1
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ht (div_nonpos_of_nonpos_of_nonneg hl hlog2))

/-- The entropy from a subset of eigenvalues with a common lower bound on
their positive surprisals is at least that lower bound times their total mass. -/
theorem entropy_ge_bulk {ι : Type*} [Fintype ι] (eigenvalue : ι → ℝ) (bulk : Finset ι) (L : ℝ)
    (heigenvalue : ∀ i, 0 ≤ eigenvalue i) (heigenvalue1 : ∀ i, eigenvalue i ≤ 1)
    (hbulk : ∀ i ∈ bulk, 0 < eigenvalue i → L ≤ -(Real.log (eigenvalue i) / Real.log 2)) :
    L*(∑ i ∈ bulk, eigenvalue i) ≤ -(∑ i, eigenvalue i * (Real.log (eigenvalue i) / Real.log 2)) := by
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  calc
    _ ≤ ∑ i ∈ bulk, entropyTerm (eigenvalue i) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases h : eigenvalue i=0
      · simp [h,entropyTerm]
      · have hp := lt_of_le_of_ne (heigenvalue i) (Ne.symm h)
        have hh := mul_le_mul_of_nonneg_right (hbulk i hi hp) (heigenvalue i)
        simpa [entropyTerm,mul_comm] using hh
    _ ≤ ∑ i, entropyTerm (eigenvalue i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        entropyTerm_nonneg (heigenvalue i) (heigenvalue1 i)
    _ = _ := rfl

/-- The eventual bulk mass and surprisal estimates imply the entropy
inequality with the finite quantifier order of the frozen target. -/
theorem eventual_entropy_ge_of_bulk {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (eigenvalue : (n : ℕ) → ι n → ℝ) (scale : ℕ → ℝ)
    (hscale : ∀ n, 0 ≤ scale n)
    (heigenvalue : ∀ n i, 0 ≤ eigenvalue n i) (hmass : ∀ n, (∑ i, eigenvalue n i) = 1)
    (hbulk : ∀ ε : ℝ, 0 < ε → ∃ bulk : (n : ℕ) → Finset (ι n),
      ∀ᶠ n in atTop,
        1-ε ≤ ∑ i ∈ bulk n, eigenvalue n i ∧
        ∀ i ∈ bulk n, 0 < eigenvalue n i → (1-ε)*scale n ≤ -(Real.log (eigenvalue n i) / Real.log 2)) :
    ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (1-δ)*scale n ≤ -(∑ i, eigenvalue n i * (Real.log (eigenvalue n i) / Real.log 2)) := by
  classical
  intro δ hδ
  let ε := min (δ/2) (1/2)
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε₁ : ε ≤ 1/2 := min_le_right _ _
  have hεδ : ε ≤ δ/2 := min_le_left _ _
  obtain ⟨bulk,hb⟩ := hbulk ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 hb
  refine ⟨N+1,by omega,?_⟩
  intro n hn
  have heigenvalue1 (i : ι n) : eigenvalue n i ≤ 1 := by
    rw [← hmass n]
    exact Finset.single_le_sum (f := eigenvalue n) (fun j _ => heigenvalue n j) (Finset.mem_univ i)
  obtain ⟨hm,hL⟩ := hN n (by omega)
  have hbnd : 0 ≤ (1-ε)*scale n := mul_nonneg (by linarith) (hscale n)
  have hεsq : 1-δ ≤ (1-ε)^2 := by nlinarith [sq_nonneg ε]
  calc
    _ ≤ (1-ε)^2 * scale n := mul_le_mul_of_nonneg_right hεsq (hscale n)
    _ = ((1-ε)*scale n)*(1-ε) := by ring
    _ ≤ ((1-ε)*scale n)*(∑ i ∈ bulk n, eigenvalue n i) := mul_le_mul_of_nonneg_left hm hbnd
    _ ≤ _ := entropy_ge_bulk (eigenvalue n) (bulk n) _ (heigenvalue n) heigenvalue1 hL

end ReflectionEntropy
