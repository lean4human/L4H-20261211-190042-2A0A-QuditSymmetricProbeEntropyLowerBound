import ParityDensity
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

open Finset
open scoped BigOperators

namespace ReflectionEntropy

noncomputable def parityQ (s : ℝ) : ℝ := (1 - s) / (1 + s)

noncomputable def cutoffChooseRatio (k m u : ℕ) : ℝ :=
  if u ≤ m then ((k + m - u).choose k : ℝ) / ((k + m).choose k : ℝ) else 0

noncomputable def coefficientFactor (k m j : ℕ) : ℝ :=
  ((m : ℝ) - j) / ((k : ℝ) + m - j)

private theorem choose_ratio_step (k m u : ℕ) (hu : u < m) :
    cutoffChooseRatio k m (u + 1) = cutoffChooseRatio k m u * coefficientFactor k m u := by
  have hU : u + 1 ≤ m := hu
  have hdiff : k + m - (u+1) + 1 = k + m - u := by omega
  have harg : k + m - u - k = m - u := by omega
  have hM : ((m - u : ℕ) : ℝ) = (m : ℝ) - u := Nat.cast_sub hu.le
  have hK : ((k+m-u : ℕ) : ℝ) = (k : ℝ)+m-u := by
    rw [Nat.cast_sub (by omega), Nat.cast_add]
  have hc := Nat.choose_mul_succ_eq (k + m - (u+1)) k
  rw [hdiff, harg] at hc
  have hcast : ((k + m - (u+1)).choose k : ℝ) * (k + m - u) =
      ((k + m - u).choose k : ℝ) * (m - u) := by
    have hh : (((k + m - (u+1)).choose k * (k+m-u) : ℕ) : ℝ) =
        (((k+m-u).choose k * (m-u) : ℕ) : ℝ) := congrArg (fun x : ℕ => (x : ℝ)) hc
    simpa only [Nat.cast_mul, hM, hK] using hh
  have hKpos : 0 < (k : ℝ) + m - u := by
    rw [← hK]
    exact_mod_cast (show 0 < k+m-u by omega)
  unfold cutoffChooseRatio coefficientFactor
  rw [ite_eq_left hU, ite_eq_left hu.le, (eq_div_iff hKpos.ne').2 hcast]
  ring

theorem cutoffChooseRatio_eq_prod (k m u : ℕ) (hu : u ≤ m) :
    cutoffChooseRatio k m u = ∏ j ∈ range u, coefficientFactor k m j := by
  induction u with
  | zero =>
    have hpos : ((k+m).choose k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_add_right k m)).ne'
    simp [cutoffChooseRatio, hpos]
  | succ u ih =>
    rw [choose_ratio_step k m u hu, prod_range_succ, ih (by omega)]

theorem parityQ_nonneg {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) : 0 ≤ parityQ s := by
  exact div_nonneg (sub_nonneg.2 ht) (by linarith)

theorem parityQ_lt_one {s : ℝ} (hs : 0 < s) : parityQ s < 1 := by
  exact (div_lt_one (by linarith)).2 (by linarith)

theorem parityQ_antitone {l s : ℝ} (hl : 0 ≤ l) (hls : l ≤ s) : parityQ s ≤ parityQ l := by
  unfold parityQ
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith

private theorem coefficientFactor_error {n k m η j : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hrel : n = k + 2*m + η) (hj : j ≤ m) :
    0 ≤ coefficientFactor k m j ∧
      0 ≤ parityQ ((k : ℝ)/n) - coefficientFactor k m j ∧
      parityQ ((k : ℝ)/n) - coefficientFactor k m j ≤ ((η : ℝ)+2*j)/n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
  have hrel' : (n : ℝ) = k + 2*m + η := by exact_mod_cast hrel
  have hA : 0 < (n : ℝ) + k := by positivity
  have hB : 0 < (k : ℝ) + m - j := by linarith
  have hQ : parityQ ((k : ℝ)/n) = ((n : ℝ)-k)/(n+k) := by
    unfold parityQ
    field_simp [hn'.ne', hA.ne']
  have hdiff : parityQ ((k : ℝ)/n) - coefficientFactor k m j =
      (((η : ℝ)+2*j) * k) / (((n : ℝ)+k) * ((k : ℝ)+m-j)) := by
    unfold coefficientFactor
    rw [hQ]
    field_simp [hA.ne', hB.ne']
    rw [hrel']
    ring
  have hC : 0 ≤ (η : ℝ) + 2*j := by positivity
  refine ⟨div_nonneg (sub_nonneg.2 hj') hB.le, ?_, ?_⟩
  · rw [hdiff]
    exact div_nonneg (mul_nonneg hC hk'.le) (mul_nonneg hA.le hB.le)
  · rw [hdiff]
    apply (div_le_div_iff₀ (mul_pos hA hB) hn').2
    have h1 : (n : ℝ) * k ≤ ((n : ℝ)+k) * ((k : ℝ)+m-j) := by
      exact mul_le_mul (by linarith) (by linarith) hk'.le hA.le
    nlinarith [mul_le_mul_of_nonneg_left h1 hC]

private theorem prod_error_le {f : ℕ → ℝ} {q D : ℝ} {u : ℕ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hD : 0 ≤ D)
    (hf : ∀ j < u, 0 ≤ f j ∧ 0 ≤ q - f j ∧ q - f j ≤ D) :
    0 ≤ q ^ u - ∏ j ∈ range u, f j ∧ q ^ u - ∏ j ∈ range u, f j ≤ u * D := by
  induction u with
  | zero => simp
  | succ u ih =>
    obtain ⟨h₀,h₁⟩ := ih (fun j hj => hf j (hj.trans u.lt_succ_self))
    obtain ⟨h₂,h₃,h₄⟩ := hf u u.lt_succ_self
    rw [pow_succ, prod_range_succ]
    have hEq : q ^ u * q - (∏ j ∈ range u, f j) * f u =
        (q ^ u - ∏ j ∈ range u, f j) * f u + q ^ u * (q - f u) := by ring
    rw [hEq]
    refine ⟨by positivity, ?_⟩
    have hx : (q ^ u - ∏ j ∈ range u, f j) * f u ≤ (u : ℝ) * D := by
      exact (mul_le_mul_of_nonneg_right h₁ h₂).trans
        (mul_le_of_le_one_right (by positivity) (by linarith))
    have hy : q ^ u * (q - f u) ≤ D := by
      exact (mul_le_mul_of_nonneg_left h₄ (pow_nonneg hq _)).trans
        (mul_le_of_le_one_left hD (pow_le_one₀ hq hq1))
    push_cast
    linarith

theorem cutoffChooseRatio_nonneg (k m u : ℕ) : 0 ≤ cutoffChooseRatio k m u := by
  unfold cutoffChooseRatio
  split_ifs <;> positivity

theorem cutoffChooseRatio_le_pow {n k m η : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hrel : n = k + 2*m + η) (u : ℕ) :
    cutoffChooseRatio k m u ≤ parityQ ((k : ℝ)/n) ^ u := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
  have hq := parityQ_nonneg (div_nonneg hk'.le hn'.le) ((div_le_one hn').2 hkn)
  by_cases hu : u ≤ m
  · rw [cutoffChooseRatio_eq_prod k m _ hu]
    calc
      _ ≤ ∏ _j ∈ range u, parityQ ((k : ℝ)/n) := by
        exact prod_le_prod₀
          (fun j hj => (coefficientFactor_error hn hk hrel ((mem_range.1 hj).le.trans hu)).1)
          (fun j hj => sub_nonneg.1
            (coefficientFactor_error hn hk hrel ((mem_range.1 hj).le.trans hu)).2.1)
      _ = _ := by simp
  · rw [cutoffChooseRatio, ite_eq_right hu]
    exact pow_nonneg hq _

/-- A uniform error bound at every fixed coefficient before reaching the cutoff. -/
theorem cutoffChooseRatio_error {n k m η u : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hrel : n = k + 2*m + η) (hu : u ≤ m) :
    |cutoffChooseRatio k m u - parityQ ((k : ℝ)/n) ^ u| ≤
      (u : ℝ) * (((η : ℝ)+2*u)/n) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
  have hq := parityQ_nonneg (div_nonneg hk'.le hn'.le) ((div_le_one hn').2 hkn)
  have hq1 := (parityQ_lt_one (div_pos hk' hn')).le
  have hE := prod_error_le hq hq1 (show 0 ≤ ((η : ℝ)+2*u)/n by positivity) (u := u)
    (f := coefficientFactor k m) (by
      intro j hj
      obtain ⟨h₀,h₁,h₂⟩ := coefficientFactor_error hn hk hrel (hj.le.trans hu)
      have hcast : (j : ℝ) ≤ u := by exact_mod_cast hj.le
      exact ⟨h₀,h₁,h₂.trans (div_le_div_of_nonneg_right (by linarith) hn'.le)⟩)
  rw [abs_sub_comm, cutoffChooseRatio_eq_prod k m _ hu, abs_of_nonneg hE.1]
  exact hE.2

end ReflectionEntropy
