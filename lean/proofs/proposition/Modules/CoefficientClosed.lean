import CoefficientUniform

open Filter Set
open scoped Topology

namespace ReflectionEntropy

private theorem parity_binomial_sums (a : ℕ) (ha : 0 < a) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    (∑' j, coefficientWeight a 0 j * (r ^ 2) ^ j) = parityEven a r ∧
    (∑' j, coefficientWeight a 1 j * (r ^ 2) ^ j) = parityOdd a r := by
  let E := fun j => coefficientWeight a 0 j * (r ^ 2) ^ j
  let O := fun j => coefficientWeight a 1 j * (r ^ 2) ^ j
  let f := fun (x : ℝ) (j : ℕ) => (((j + (a-1)).choose (a-1) : ℝ) * x ^ j)
  have hNorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hr]
  have hNNorm : ‖-r‖ < 1 := by simpa only [norm_neg] using hNorm
  have hp : HasSum (f r) (((1-r)^a)⁻¹) := by
    unfold f
    simpa only [show a - 1 + 1 = a by omega, one_div] using
      hasSum_choose_mul_geometric_of_norm_lt_one (a-1) hNorm
  have hn : HasSum (f (-r)) (((1+r)^a)⁻¹) := by
    unfold f
    simpa only [show a - 1 + 1 = a by omega, one_div, sub_neg_eq_add] using
      hasSum_choose_mul_geometric_of_norm_lt_one (a-1) hNNorm
  have hE (j : ℕ) : f r (2*j) = E j := by
    have ha' : 2*j+(a-1) = a+0+2*j-1 := by omega
    simp only [f, E, coefficientWeight, ha', pow_mul]
  have hO (j : ℕ) : f r (2*j+1) = r * O j := by
    have ha' : 2*j+1+(a-1) = a+1+2*j-1 := by omega
    simp only [f, O, coefficientWeight, ha', pow_succ, pow_mul]
    ring
  have hNE (j : ℕ) : f (-r) (2*j) = E j := by
    rw [← hE]
    simp only [f, pow_mul]
    ring
  have hNO (j : ℕ) : f (-r) (2*j+1) = -(r * O j) := by
    rw [← hO]
    simp only [f, pow_succ, pow_mul]
    ring
  have hEi : Function.Injective (fun j : ℕ => 2*j) := by
    intro x y h
    change 2*x = 2*y at h
    omega
  have hOi : Function.Injective (fun j : ℕ => 2*j+1) := by
    intro x y h
    change 2*x+1 = 2*y+1 at h
    omega
  have hA : (∑' j, E j) + r * (∑' j, O j) = (((1-r)^a)⁻¹) := by
    have h := (tsum_even_add_odd (hp.summable.comp_injective hEi)
      (hp.summable.comp_injective hOi)).trans hp.tsum_eq
    simpa only [hE, hO, tsum_mul_left] using h
  have hB : (∑' j, E j) - r * (∑' j, O j) = (((1+r)^a)⁻¹) := by
    have h := (tsum_even_add_odd (hn.summable.comp_injective hEi)
      (hn.summable.comp_injective hOi)).trans hn.tsum_eq
    simpa only [hNE, hNO, tsum_neg, tsum_mul_left, ← sub_eq_add_neg] using h
  change (∑' j, E j) = parityEven a r ∧ (∑' j, O j) = parityOdd a r
  constructor
  · unfold parityEven
    linarith
  · unfold parityOdd
    apply (eq_div_iff (mul_ne_zero (by norm_num) hr.ne')).2
    linarith

theorem coefficientLimit_eq_parity (a η : ℕ) (ha : 0 < a) (hη : η < 2)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    coefficientLimit a η s =
      if η = 0 then parityEven a (parityRatio s) else parityOdd a (parityRatio s) := by
  have hr : 0 < parityRatio s := Real.sqrt_pos.2 (div_pos (by linarith) (by linarith))
  have hr1 : parityRatio s < 1 := by
    apply (Real.sqrt_lt' zero_lt_one).2
    rw [one_pow]
    exact parityQ_lt_one hs
  have hq : parityRatio s ^ 2 = parityQ s := Real.sq_sqrt (parityQ_nonneg hs.le hs'.le)
  obtain ⟨he, ho⟩ := parity_binomial_sums a ha hr hr1
  rw [hq] at he ho
  have hcases : η = 0 ∨ η = 1 := by omega
  rcases hcases with rfl | rfl
  · simpa [coefficientLimit] using he
  · simpa [coefficientLimit] using ho

/-- Compact coefficient asymptotics with exactly the two closed-form parity profiles. -/
theorem finiteCoefficient_uniform_parities (a : ℕ) (ha : 0 < a) {l u : ℝ}
    (hl : 0 < l) (hlu : l ≤ u) (hu : u < 1) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, (k : ℝ)/n ∈ Icc l u →
      let m := (n - k) / 2
      let η := (n - k) % 2
      let s := (k : ℝ) / n
      |finiteCoefficient a k m η / ((k+m).choose k : ℝ) -
        (if η = 0 then parityEven a (parityRatio s) else parityOdd a (parityRatio s))| ≤ ε := by
  intro ε hε
  filter_upwards [finiteCoefficient_uniform a 0 ha hl hlu hu ε hε,
    finiteCoefficient_uniform a 1 ha hl hlu hu ε hε] with n hn0 hn1 k hk hs
  dsimp only
  let m := (n - k) / 2
  let η := (n - k) % 2
  have hη : η < 2 := Nat.mod_lt _ (by decide)
  have hrel : n = k + 2*m + η := by dsimp [m, η]; omega
  change |finiteCoefficient a k m η / ((k+m).choose k : ℝ) - _| ≤ _
  rw [← coefficientLimit_eq_parity a η ha hη (hl.trans_le hs.1) (hs.2.trans_lt hu)]
  rcases (show η = 0 ∨ η = 1 by omega) with hz | ho
  · simpa only [hz] using hn0 k m (by omega) hs
  · simpa only [ho] using hn1 k m (by omega) hs

end ReflectionEntropy
