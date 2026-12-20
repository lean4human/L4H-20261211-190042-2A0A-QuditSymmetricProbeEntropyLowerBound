import ParityDensity
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set
open scoped Topology

namespace ReflectionEntropy

noncomputable def bulkPrimitive (a : ℕ) (s : ℝ) : ℝ :=
  ((1 - bulkRoot s) ^ (a + 1) - (1 + bulkRoot s) ^ (a + 1)) / (2 : ℝ) ^ (a + 1)

theorem continuous_bulkPrimitive (a : ℕ) : Continuous (bulkPrimitive a) := by
  have hv : Continuous bulkRoot := by
    unfold bulkRoot
    exact Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
  unfold bulkPrimitive
  exact (((continuous_const.sub hv).pow (a + 1)).sub
    ((continuous_const.add hv).pow (a + 1))).div_const _

theorem hasDerivAt_bulkPrimitive (a : ℕ) {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    HasDerivAt (bulkPrimitive a) (bulkDensity a s) s := by
  have hh : 0 < 1 - s ^ 2 := by nlinarith [mul_pos hs (sub_pos.2 ht)]
  have hroot : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * s)) s := by
    simpa using ((hasDerivAt_id' s).fun_pow 2).const_sub (1 : ℝ)
  have hv : HasDerivAt bulkRoot (-(s / bulkRoot s)) s := by
    unfold bulkRoot
    convert hroot.sqrt hh.ne' using 1
    field_simp [(Real.sqrt_pos.2 hh).ne']
  have hl := (hv.const_sub (1 : ℝ)).fun_pow (a + 1)
  have hr := (hv.const_add (1 : ℝ)).fun_pow (a + 1)
  unfold bulkPrimitive
  convert HasDerivAt.div_const (hl.sub hr) ((2 : ℝ) ^ (a + 1)) using 1
  unfold bulkDensity
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  ring

theorem bulkDensity_nonneg (a : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ bulkDensity a s := by
  have hv : 0 ≤ bulkRoot s := Real.sqrt_nonneg _
  have hle : bulkRoot s ≤ 1 := by
    unfold bulkRoot
    rw [Real.sqrt_le_left zero_le_one]
    nlinarith
  unfold bulkDensity
  exact mul_nonneg (by positivity)
    (add_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (sub_nonneg.2 hle) _))

theorem bulkDensity_intervalIntegrable (a : ℕ) {l u : ℝ}
    (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) :
    IntervalIntegrable (bulkDensity a) volume l u := by
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    (continuous_bulkPrimitive a).continuousOn
  · rw [min_eq_left hlu, max_eq_right hlu]
    exact fun s hs => hasDerivAt_bulkPrimitive a (hl.trans_lt hs.1) (hs.2.trans_le hu)
  · rw [min_eq_left hlu, max_eq_right hlu]
    exact fun s hs => bulkDensity_nonneg a (hl.trans hs.1.le)

theorem integral_bulkDensity (a : ℕ) {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) :
    (∫ s in l..u, bulkDensity a s) = bulkPrimitive a u - bulkPrimitive a l :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlu
    (continuous_bulkPrimitive a).continuousOn
    (fun _ hs => hasDerivAt_bulkPrimitive a (hl.trans_lt hs.1) (hs.2.trans_le hu))
    (bulkDensity_intervalIntegrable a hl hlu hu)

@[simp] theorem bulkPrimitive_zero (a : ℕ) : bulkPrimitive a 0 = -1 := by
  have h : (1 : ℝ) + 1 = 2 := by norm_num
  simp [bulkPrimitive, bulkRoot, h]

@[simp] theorem bulkPrimitive_one (a : ℕ) : bulkPrimitive a 1 = 0 := by
  simp [bulkPrimitive, bulkRoot]

theorem integral_bulkDensity_unit (a : ℕ) : (∫ s in (0 : ℝ)..1, bulkDensity a s) = 1 := by
  rw [integral_bulkDensity a le_rfl zero_le_one le_rfl, bulkPrimitive_one, bulkPrimitive_zero]
  norm_num

theorem integral_parityDensity_mean (a : ℕ) {l u : ℝ}
    (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) :
    (∫ s in l..u, (parityDensity a 0 s + parityDensity a 1 s) / 2) =
      ∫ s in l..u, bulkDensity a s :=
  intervalIntegral.integral_congr_Ioo_of_le hlu
    (fun _ hs => parityDensity_mean a (hl.trans_lt hs.1) (hs.2.trans_le hu))

theorem integral_parityDensity_mean_unit (a : ℕ) :
    (∫ s in (0 : ℝ)..1, (parityDensity a 0 s + parityDensity a 1 s) / 2) = 1 :=
  (integral_parityDensity_mean a le_rfl zero_le_one le_rfl).trans (integral_bulkDensity_unit a)

/-- Truncating both endpoints tends to preserve the full mass. -/
theorem tendsto_integral_bulkDensity_trim (a : ℕ) :
    Filter.Tendsto (fun ε : ℝ => ∫ s in ε..(1 - ε), bulkDensity a s)
      (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous (fun ε : ℝ => bulkPrimitive a (1 - ε) - bulkPrimitive a ε) :=
    ((continuous_bulkPrimitive a).comp (continuous_const.sub continuous_id)).sub
      (continuous_bulkPrimitive a)
  have hh : Filter.Tendsto (fun ε : ℝ => bulkPrimitive a (1 - ε) - bulkPrimitive a ε)
      (𝓝[>] 0) (𝓝 1) := by
    have ht : ContinuousWithinAt _ (Ioi (0 : ℝ)) 0 := hc.continuousAt.continuousWithinAt
    unfold ContinuousWithinAt at ht
    simpa using ht
  refine Filter.Tendsto.congr' ?_ hh
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
    with ε hpos hsmall
  exact (integral_bulkDensity a (le_of_lt hpos) (by linarith [mem_Iio.1 hsmall])
    (by linarith [mem_Ioi.1 hpos])).symm

theorem tendsto_integral_parityDensity_mean_trim (a : ℕ) :
    Filter.Tendsto
      (fun ε : ℝ => ∫ s in ε..(1 - ε), (parityDensity a 0 s + parityDensity a 1 s) / 2)
      (𝓝[>] 0) (𝓝 1) := by
  refine Filter.Tendsto.congr' ?_ (tendsto_integral_bulkDensity_trim a)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
    with ε hpos hsmall
  exact (integral_parityDensity_mean a (le_of_lt hpos) (by linarith [mem_Iio.1 hsmall])
    (by linarith [mem_Ioi.1 hpos])).symm

end ReflectionEntropy
