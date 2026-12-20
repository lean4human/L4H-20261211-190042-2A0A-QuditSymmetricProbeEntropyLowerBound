import CoefficientUniform
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PowerSeries.Substitution

open Finset PowerSeries
open scoped BigOperators PowerSeries

namespace ReflectionEntropy

private noncomputable def inverseSeries (r : ℕ) : ℝ⟦X⟧ := (invOneSubPow ℝ r).val

private theorem inverseSeries_mul (r s : ℕ) :
    inverseSeries r * inverseSeries s = inverseSeries (r+s) := by
  rw [inverseSeries, inverseSeries, inverseSeries, ← Units.val_mul, ← invOneSubPow_add]

private theorem inverseSeries_coeff (r j : ℕ) (hr : 0 < r) :
    coeff j (inverseSeries r) = ((r-1+j).choose (r-1) : ℝ) := by
  rw [inverseSeries, invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℝ r hr, coeff_mk]

private theorem inverseSeries_cancel (r : ℕ) :
    inverseSeries r * (1 - X : ℝ⟦X⟧)^r = 1 := by
  rw [← invOneSubPow_inv_eq_one_sub_pow]
  exact (invOneSubPow ℝ r).val_inv

private theorem inverseSeries_rescale_mul (r : ℕ) :
    rescale (-1 : ℝ) (inverseSeries r) * inverseSeries r =
      subst ((X : ℝ⟦X⟧)^2) (inverseSeries r) := by
  let U := rescale (-1 : ℝ) (inverseSeries r)
  let V := inverseSeries r
  let W := subst ((X : ℝ⟦X⟧)^2) (inverseSeries r)
  let B := (1 - X^2 : ℝ⟦X⟧)^r
  have hU : U * (1 + X : ℝ⟦X⟧)^r = 1 := by
    have h := congrArg (rescale (-1 : ℝ)) (inverseSeries_cancel r)
    simpa only [map_mul, map_pow, map_sub, map_one, rescale_neg_one_X, sub_neg_eq_add] using h
  have hR : (1 - X^2 : ℝ⟦X⟧) = (1+X)*(1-X) := by ring
  have hUV : (U*V)*B = 1 := by
    unfold B
    rw [hR, mul_pow, mul_mul_mul_comm, hU, inverseSeries_cancel, mul_one]
  have hW : W*B = 1 := by
    have hx := HasSubst.X_pow (R := ℝ) (show (2 : ℕ) ≠ 0 by decide)
    let φ : ℝ⟦X⟧ →ₐ[ℝ] ℝ⟦X⟧ := substAlgHom hx
    have h := congrArg φ (inverseSeries_cancel r)
    rw [map_mul, map_pow, map_sub, map_one, substAlgHom_X] at h
    simpa only [W, B, φ, coe_substAlgHom] using h
  change U*V = W
  calc
    _ = (U*V)*(W*B) := by rw [hW, mul_one]
    _ = W*((U*V)*B) := by ring
    _ = _ := by rw [hUV, mul_one]

private theorem coeff_signed_convolution (a n k : ℕ) (hk : k ≤ n) :
    coeff (n-k) (rescale (-1 : ℝ) (inverseSeries (k+1)) * inverseSeries (a+k+1)) =
      ∑ r ∈ range (n-k+1),
        ((r+k).choose k : ℝ) * ((n-r+a).choose (a+k) : ℝ) * (-1 : ℝ)^r := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro r hr
  have hr' := mem_range.1 hr
  simp only [coeff_rescale, inverseSeries_coeff _ _ (Nat.succ_pos _), Nat.succ_sub_one]
  rw [Nat.add_comm k r, show a+k+(n-k-r) = n-r+a by omega]
  ring

private theorem coeff_even_convolution (a n k : ℕ) (ha : 0 < a) :
    coeff (n-k) (subst ((X : ℝ⟦X⟧)^2) (inverseSeries (k+1)) * inverseSeries a) =
      finiteCoefficient a k ((n-k)/2) ((n-k)%2) := by
  let N := n-k
  let m := N/2
  let η := N%2
  have hN : N = 2*m+η := by dsimp [m,η]; omega
  have hη : η < 2 := Nat.mod_lt _ (by decide)
  change coeff N (subst ((X : ℝ⟦X⟧)^2) (inverseSeries (k+1)) * inverseSeries a) =
    finiteCoefficient a k m η
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_subst_X_pow (by decide : (2 : ℕ) ≠ 0), Algebra.algebraMap_self,
    RingHom.id_apply, inverseSeries_coeff _ _ (Nat.succ_pos _), inverseSeries_coeff a _ ha,
    Nat.succ_sub_one, ite_mul, zero_mul, ← sum_filter]
  unfold finiteCoefficient
  refine sum_bij (fun r _ => m-r/2) ?_ ?_ ?_ ?_
  · intro r hr
    obtain ⟨hr,he⟩ := mem_filter.1 hr
    apply mem_range.2
    omega
  · intro r hr s hs heq
    obtain ⟨hr,hr₂⟩ := mem_filter.1 hr
    obtain ⟨hs,hs₂⟩ := mem_filter.1 hs
    have hr' := mem_range.1 hr
    have hs' := mem_range.1 hs
    omega
  · intro j hj
    have hj' := mem_range.1 hj
    refine ⟨2*(m-j), mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩, by omega⟩
  · intro r hr
    obtain ⟨hr,he⟩ := mem_filter.1 hr
    have hr' := mem_range.1 hr
    have hi : a-1+(N-r) = a+η+2*(m-r/2)-1 := by omega
    rw [coefficientWeight, hi, show k+m-(m-r/2)=k+r/2 by omega]
    exact mul_comm _ _

/-- The alternating Rodrigues moment is the exact finite coefficient used in the spectral weight. -/
theorem signed_convolution_eq_finiteCoefficient (a n k : ℕ) (ha : 0 < a) (hk : k ≤ n) :
    (∑ r ∈ range (n-k+1),
      ((r+k).choose k : ℝ) * ((n-r+a).choose (a+k) : ℝ) * (-1 : ℝ)^r) =
      finiteCoefficient a k ((n-k)/2) ((n-k)%2) := by
  have hfactor : rescale (-1 : ℝ) (inverseSeries (k+1)) * inverseSeries (a+k+1) =
      subst ((X : ℝ⟦X⟧)^2) (inverseSeries (k+1)) * inverseSeries a := by
    rw [show a+k+1=(k+1)+a by omega, ← inverseSeries_mul (k+1) a,
      ← mul_assoc, inverseSeries_rescale_mul]
  rw [← coeff_signed_convolution a n k hk, hfactor, coeff_even_convolution a n k ha]

end ReflectionEntropy
