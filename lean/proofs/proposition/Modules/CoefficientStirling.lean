import CoefficientClosed
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Central

open Filter
open scoped Topology

namespace ReflectionEntropy

noncomputable def scaledCentralBinom (n : ℕ) : ℝ :=
  (n.centralBinom : ℝ) / (4 : ℝ) ^ n * Real.sqrt n

theorem scaledCentralBinom_eq (n : ℕ) (hn : 0 < n) :
    scaledCentralBinom n = Stirling.stirlingSeq (2*n) / Stirling.stirlingSeq n ^ 2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn'
  have hs₂ : Real.sqrt (2 * (n : ℝ)) ^ 2 = 2 * n :=
    Real.sq_sqrt (by positivity)
  have hs₄ : Real.sqrt (4 * (n : ℝ)) = 2 * Real.sqrt n := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    rw [show Real.sqrt 4 = 2 by
      convert Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num) using 1
      norm_num]
  have hf : ((n.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have hF : (((2*n).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have hpow : (2 * (n : ℝ) / Real.exp 1) ^ (2*n) =
      (4 : ℝ) ^ n * (((n : ℝ)/Real.exp 1) ^ n) ^ 2 := by
    rw [show 2 * (n : ℝ) / Real.exp 1 = 2 * ((n : ℝ)/Real.exp 1) by ring,
      pow_mul, mul_pow, mul_pow, pow_right_comm ((n : ℝ)/Real.exp 1) 2 n]
    norm_num
  unfold scaledCentralBinom Stirling.stirlingSeq
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.cast_choose ℝ (by omega), show 2*n-n=n by omega]
  push_cast
  rw [show 2 * (2 * (n : ℝ)) = 4*n by ring, hs₄, hpow,
    div_pow (n.factorial : ℝ) (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) 2,
    mul_pow, hs₂]
  field_simp [hf, hF, hs.ne', hn'.ne', Real.exp_ne_zero]
  rw [Real.sq_sqrt hn'.le]

theorem tendsto_scaledCentralBinom :
    Tendsto scaledCentralBinom atTop (𝓝 ((Real.sqrt Real.pi)⁻¹)) := by
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hDouble : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_id.const_mul_atTop' (by decide)
  have h := (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hDouble).div
     (Stirling.tendsto_stirlingSeq_sqrt_pi.pow 2) (pow_ne_zero _ hπ.ne')
  have hLim : Real.sqrt Real.pi / Real.sqrt Real.pi ^ 2 = (Real.sqrt Real.pi)⁻¹ := by
    field_simp [hπ.ne']
  rw [hLim] at h
  refine Filter.Tendsto.congr' ?_ h
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact (scaledCentralBinom_eq n hn).symm

theorem centralBinom_ratio_eq (k m : ℕ) (hm : 0 < m) :
    (4 : ℝ)^k * (m.centralBinom : ℝ) / ((k+m).centralBinom : ℝ) =
      (scaledCentralBinom m / scaledCentralBinom (k+m)) *
      (Real.sqrt (k+m : ℕ) / Real.sqrt m) := by
  have hb : (((k+m).centralBinom : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.centralBinom_ne_zero (k+m)
  have hs : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hm)).ne'
  have ht : Real.sqrt ((k+m : ℕ) : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (by exact_mod_cast (show 0 < k+m by omega))).ne'
  unfold scaledCentralBinom
  rw [pow_add]
  field_simp [hb, hs, ht]

end ReflectionEntropy
