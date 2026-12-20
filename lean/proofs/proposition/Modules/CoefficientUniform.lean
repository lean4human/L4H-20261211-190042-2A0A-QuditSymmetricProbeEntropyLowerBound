import CoefficientRatio
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Filter Finset Set
open scoped BigOperators Topology

namespace ReflectionEntropy

/-- Polynomial weights in the two parity subseries. -/
noncomputable def coefficientWeight (a η u : ℕ) : ℝ :=
  ((a + η + 2*u - 1).choose (a - 1) : ℝ)

noncomputable def finiteCoefficient (a k m η : ℕ) : ℝ :=
  ∑ j ∈ range (m + 1), coefficientWeight a η j * ((k+m-j).choose k : ℝ)

noncomputable def coefficientLimit (a η : ℕ) (s : ℝ) : ℝ :=
  ∑' j, coefficientWeight a η j * parityQ s ^ j

private theorem coefficient_series_summable (a η : ℕ) (ha : 0 < a) {q : ℝ}
    (hq : 0 ≤ q) (hq1 : q < 1) : Summable (fun j => coefficientWeight a η j * q ^ j) := by
  have hr : ‖Real.sqrt q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply (Real.sqrt_lt' zero_lt_one).2
    simpa using hq1
  have h := summable_choose_mul_geometric_of_norm_lt_one (a - 1) hr
  have hsub := h.comp_injective (i := fun j : ℕ => η + 2*j) (by
    intro x y he
    change η + 2*x = η + 2*y at he
    omega)
  have hcoeff (j : ℕ) :
      (((η + 2*j) + (a - 1)).choose (a - 1) : ℝ) = coefficientWeight a η j := by
    unfold coefficientWeight
    congr 2
    omega
  have he (j : ℕ) : (Real.sqrt q) ^ (η + 2*j) = (Real.sqrt q) ^ η * q ^ j := by
    rw [pow_add, pow_mul, Real.sq_sqrt hq]
  by_cases hzero : q = 0
  · subst q
    refine summable_of_ne_finset_zero (s := {0}) ?_
    intro j hj
    simp only [Finset.mem_singleton] at hj
    simp [zero_pow hj]
  · have hz : (Real.sqrt q) ^ η ≠ 0 := pow_ne_zero _ (Real.sqrt_pos.2 (lt_of_le_of_ne hq (Ne.symm hzero))).ne'
    convert hsub.mul_left (((Real.sqrt q) ^ η)⁻¹) using 1
    ext j
    change _ = _ * ((((η+2*j)+(a-1)).choose (a-1) : ℝ) * (Real.sqrt q) ^ (η+2*j))
    rw [he, hcoeff]
    field_simp [hz]

private theorem cutoff_series_summable (a k m η : ℕ) :
    Summable (fun j => coefficientWeight a η j * cutoffChooseRatio k m j) := by
  refine summable_of_ne_finset_zero (s := range (m+1)) ?_
  intro j hj
  simp only [Finset.mem_range, Nat.lt_succ_iff] at hj
  simp [cutoffChooseRatio, hj]

private theorem finiteCoefficient_div_eq_tsum (a k m η : ℕ) :
    finiteCoefficient a k m η / ((k+m).choose k : ℝ) =
      ∑' j, coefficientWeight a η j * cutoffChooseRatio k m j := by
  rw [tsum_eq_sum (s := range (m+1))]
  · unfold finiteCoefficient
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro j hj
    rw [cutoffChooseRatio, ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), mul_div_assoc]
  · intro j hj
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hj
    simp [cutoffChooseRatio, hj]

private theorem summable_tail_small {f : ℕ → ℝ} (hf : Summable f) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : ℕ, (∑' j, f (j + U)) < ε := by
  have ht := hf.tendsto_sum_tsum_nat
  have ht' := (tendsto_const_nhds (x := ∑' i, f i)).sub ht
  have ht'' : Tendsto (fun U => (∑' j, f (j + U))) atTop (𝓝 0) := by
    rw [sub_self] at ht'
    refine ht'.congr fun U => ?_
    linarith [hf.sum_add_tsum_nat_add U]
  exact (ht''.eventually (Iio_mem_nhds hε)).exists

private theorem coefficient_gap_split {w g h F : ℕ → ℝ}
    (hs : Summable (fun j => w j * g j)) (ht : Summable (fun j => w j * h j))
    (hF : Summable F) (hw : ∀ j, 0 ≤ w j) (hg : ∀ j, 0 ≤ g j)
    (hgh : ∀ j, g j ≤ h j) (hhF : ∀ j, w j * h j ≤ F j)
    {U : ℕ} {D : ℕ → ℝ} (hD : ∀ j < U, h j - g j ≤ D j) :
    |(∑' j, w j * g j) - (∑' j, w j * h j)| ≤
      (∑ j ∈ range U, w j * D j) + ∑' j, F (j + U) := by
  have hge : (∑' j, w j * g j) ≤ ∑' j, w j * h j := by
    exact hs.tsum_le_tsum (fun j => mul_le_mul_of_nonneg_left (hgh j) (hw j)) ht
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hge)]
  have he := ht.sum_add_tsum_nat_add U
  have he' := hs.sum_add_tsum_nat_add U
  have hpre : (∑ j ∈ range U, w j * h j) - (∑ j ∈ range U, w j * g j) ≤
      ∑ j ∈ range U, w j * D j := by
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro j hj
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hD j (Finset.mem_range.1 hj)) (hw j)
  have htail := (ht.comp_injective (i := fun j => j + U) (add_left_injective U)).tsum_le_tsum
    (fun j => hhF (j + U)) (hF.comp_injective (add_left_injective U))
  have htail' : 0 ≤ ∑' j, w (j + U) * g (j + U) := tsum_nonneg (fun j => mul_nonneg (hw _) (hg _))
  linarith

/-- Uniform compact convergence of the exact finite coefficient divided by `choose (k+m) k`. -/
theorem finiteCoefficient_uniform (a η : ℕ) (ha : 0 < a) {l u : ℝ}
    (hl : 0 < l) (hlu : l ≤ u) (hu : u < 1) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k m : ℕ, n = k + 2*m + η →
      (k : ℝ)/n ∈ Icc l u →
      |finiteCoefficient a k m η / ((k+m).choose k : ℝ) - coefficientLimit a η ((k : ℝ)/n)| ≤ ε := by
  intro ε hε
  let w := coefficientWeight a η
  let Q := parityQ l
  have hQ0 : 0 ≤ Q := parityQ_nonneg hl.le (hlu.trans hu.le)
  have hQ1 : Q < 1 := parityQ_lt_one hl
  have hF := coefficient_series_summable a η ha hQ0 hQ1
  obtain ⟨U, hU⟩ := summable_tail_small hF (half_pos hε)
  let C : ℝ := ∑ j ∈ range U, w j * ((j : ℝ) * ((η : ℝ) + 2*j))
  have hC : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat C
  obtain ⟨N, hN⟩ := exists_nat_gt (((2*U+η : ℕ) : ℝ) / (1-u))
  filter_upwards [eventually_ge_atTop (max 1 N), hC.eventually (Iio_mem_nhds (half_pos hε))]
    with n hn hsmall k m hrel hs
  have hnpos : 0 < n := (le_max_left 1 N).trans hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hnpos
  have hk : 0 < k := by
    have hpos : 0 < (k : ℝ) := (div_pos_iff_of_pos_right hn').1 (hl.trans_le hs.1)
    exact_mod_cast hpos
  have hNu : (N : ℝ) ≤ n := by exact_mod_cast (le_max_right 1 N).trans hn
  have hu' := (div_lt_iff₀ (sub_pos.2 hu)).1 (hN.trans_le hNu)
  have hk' := (div_le_iff₀ hn').1 hs.2
  have hrel' : (n : ℝ) = k + 2*m + η := by exact_mod_cast hrel
  have hUm : U ≤ m := by
    have h := show (U : ℝ) ≤ m by push_cast at hu'; nlinarith
    exact_mod_cast h
  have hq0 : 0 ≤ parityQ ((k : ℝ)/n) := parityQ_nonneg (hl.le.trans hs.1) (hs.2.trans hu.le)
  have hq1 : parityQ ((k : ℝ)/n) < 1 := parityQ_lt_one (hl.trans_le hs.1)
  have hg := coefficient_series_summable a η ha hq0 hq1
  have hqQ := parityQ_antitone hl.le hs.1
  rw [finiteCoefficient_div_eq_tsum, coefficientLimit]
  have hw (j : ℕ) : 0 ≤ w j := by unfold w coefficientWeight; positivity
  refine (coefficient_gap_split (cutoff_series_summable a k m η) hg hF hw
    (cutoffChooseRatio_nonneg k m) (cutoffChooseRatio_le_pow hnpos hk hrel)
    (fun j => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hqQ _) (hw j))
    (U := U) (D := fun j => ((j : ℝ) * ((η : ℝ) + 2*j)) / n) ?_).trans ?_
  · intro j hj
    have h := cutoffChooseRatio_error hnpos hk hrel (hj.le.trans hUm)
    rw [abs_sub_comm] at h
    convert (le_abs_self _).trans h using 1
    ring
  · have he : (∑ j ∈ range U, w j * (((j : ℝ) * ((η : ℝ) + 2*j)) / n)) = C / n := by
      unfold C
      rw [Finset.sum_div]
      apply sum_congr rfl
      intro j _
      ring
    rw [he]
    exact le_of_lt ((add_lt_add hsmall hU).trans_eq (by ring))

end ReflectionEntropy
