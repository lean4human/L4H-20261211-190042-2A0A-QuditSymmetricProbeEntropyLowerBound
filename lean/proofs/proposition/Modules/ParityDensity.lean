import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ReflectionEntropy

noncomputable def parityRatio (s : ℝ) : ℝ := Real.sqrt ((1 - s) / (1 + s))

noncomputable def bulkRoot (s : ℝ) : ℝ := Real.sqrt (1 - s ^ 2)

noncomputable def parityEven (a : ℕ) (r : ℝ) : ℝ :=
  (((1 - r) ^ a)⁻¹ + ((1 + r) ^ a)⁻¹) / 2

noncomputable def parityOdd (a : ℕ) (r : ℝ) : ℝ :=
  (((1 - r) ^ a)⁻¹ - ((1 + r) ^ a)⁻¹) / (2 * r)

noncomputable def parityDensity (a η : ℕ) (s : ℝ) : ℝ :=
  2 * (a + 1 : ℝ) * s ^ (2 * a + 1) * (1 - s) ^ ((η : ℝ) - 1 / 2) /
    (1 + s) ^ ((η : ℝ) + (a : ℝ) + 1 / 2) *
    (if η = 0 then parityEven a (parityRatio s) else parityOdd a (parityRatio s)) ^ 2

noncomputable def bulkDensity (a : ℕ) (s : ℝ) : ℝ :=
  (a + 1 : ℝ) / (2 : ℝ) ^ (a + 1) * (s / bulkRoot s) *
    ((1 + bulkRoot s) ^ a + (1 - bulkRoot s) ^ a)

private theorem parityRatio_pos {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    0 < parityRatio s := by
  unfold parityRatio
  exact Real.sqrt_pos.2 (div_pos (by linarith) (by linarith))

private theorem bulkRoot_pos {s : ℝ} (hs : 0 < s) (ht : s < 1) : 0 < bulkRoot s := by
  unfold bulkRoot
  exact Real.sqrt_pos.2 (by nlinarith [mul_pos hs (sub_pos.2 ht)])

private theorem roots_mul {s : ℝ} (ht : s < 1) :
    Real.sqrt (1 - s) * Real.sqrt (1 + s) = bulkRoot s := by
  unfold bulkRoot
  rw [← Real.sqrt_mul (show 0 ≤ 1 - s by linarith)]
  congr 1
  ring

private theorem parity_prefactor (a η : ℕ) {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    2 * (a + 1 : ℝ) * s ^ (2 * a + 1) * (1 - s) ^ ((η : ℝ) - 1 / 2) /
        (1 + s) ^ ((η : ℝ) + (a : ℝ) + 1 / 2) =
      2 * (a + 1 : ℝ) * (s / bulkRoot s) * (s ^ 2 / (1 + s)) ^ a *
        ((1 - s) / (1 + s)) ^ η := by
  have h₁ : 0 < 1 - s := by linarith
  have h₂ : 0 < 1 + s := by linarith
  rw [Real.rpow_sub h₁, Real.rpow_add h₂, Real.rpow_add h₂]
  simp only [Real.rpow_natCast, ← Real.sqrt_eq_rpow, div_pow]
  rw [pow_succ s, pow_mul s 2 a, ← roots_mul ht]
  field_simp [h₂.ne', (Real.sqrt_pos.2 h₁).ne', (Real.sqrt_pos.2 h₂).ne']

private theorem parity_square_sum (a : ℕ) (u r : ℝ) (hr : r ≠ 0) :
    u ^ a * (parityEven a r ^ 2 + r ^ 2 * parityOdd a r ^ 2) =
      (((u / (1 - r) ^ 2) ^ a) + ((u / (1 + r) ^ 2) ^ a)) / 2 := by
  have hidentity (x y : ℝ) :
      ((x + y) / 2) ^ 2 + r ^ 2 * ((x - y) / (2 * r)) ^ 2 = (x ^ 2 + y ^ 2) / 2 := by
    field_simp [hr]
    ring
  rw [parityEven, parityOdd, hidentity, div_pow, div_pow,
    pow_right_comm (1 - r) 2 a, pow_right_comm (1 + r) 2 a]
  simp only [div_eq_mul_inv, inv_pow]
  ring

private theorem parity_square_denominators {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    (1 + s) * (1 - parityRatio s) ^ 2 = 2 * (1 - bulkRoot s) ∧
    (1 + s) * (1 + parityRatio s) ^ 2 = 2 * (1 + bulkRoot s) := by
  have h₁ : 0 < 1 - s := by linarith
  have h₂ : 0 < 1 + s := by linarith
  have hsq := Real.sq_sqrt (div_nonneg h₁.le h₂.le)
  change parityRatio s ^ 2 = (1 - s) / (1 + s) at hsq
  have hcross : (1 + s) * parityRatio s = bulkRoot s := by
    rw [← roots_mul ht, parityRatio, Real.sqrt_div h₁.le]
    have h := Real.sq_sqrt h₂.le
    rw [← mul_div_assoc]
    apply (div_eq_iff (Real.sqrt_pos.2 h₂).ne').2
    calc
      (1 + s) * Real.sqrt (1 - s) = Real.sqrt (1 + s) ^ 2 * Real.sqrt (1 - s) :=
        congrArg (· * Real.sqrt (1 - s)) h.symm
      _ = _ := by ring
  have hsquare : (1 + s) * parityRatio s ^ 2 = 1 - s := by
    rw [hsq, mul_div_cancel₀ _ h₂.ne']
  constructor
  · linear_combination hsquare - 2 * hcross
  · linear_combination hsquare + 2 * hcross

private theorem parity_square_quotients {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    s ^ 2 / (1 + s) / (1 - parityRatio s) ^ 2 = (1 + bulkRoot s) / 2 ∧
    s ^ 2 / (1 + s) / (1 + parityRatio s) ^ 2 = (1 - bulkRoot s) / 2 := by
  have hv : bulkRoot s ^ 2 = 1 - s ^ 2 :=
    Real.sq_sqrt (by nlinarith [mul_pos hs (sub_pos.2 ht)])
  have hlt : bulkRoot s < 1 := by
    have hnonneg : 0 ≤ bulkRoot s := Real.sqrt_nonneg _
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.2 hn) (add_nonneg hnonneg zero_le_one)]
  have hvpos := bulkRoot_pos hs ht
  obtain ⟨hm, hp⟩ := parity_square_denominators hs ht
  constructor
  · rw [div_div, hm]
    field_simp [show 1 - bulkRoot s ≠ 0 by linarith]
    linear_combination hv
  · rw [div_div, hp]
    field_simp [show 1 + bulkRoot s ≠ 0 by linarith]
    linear_combination hv

/-- The equal mixture of the two parity limits has a single square-root density. -/
theorem parityDensity_mean (a : ℕ) {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    (parityDensity a 0 s + parityDensity a 1 s) / 2 = bulkDensity a s := by
  unfold parityDensity
  rw [parity_prefactor a 0 hs ht, parity_prefactor a 1 hs ht]
  simp only [pow_zero, mul_one, pow_one, Nat.one_ne_zero, ite_true, ite_false]
  have hq : (1 - s) / (1 + s) = parityRatio s ^ 2 := by
    symm
    exact Real.sq_sqrt (by positivity)
  rw [hq]
  have hfactor :
      (2 * (a + 1 : ℝ) * (s / bulkRoot s) * (s ^ 2 / (1 + s)) ^ a *
          parityEven a (parityRatio s) ^ 2 +
        2 * (a + 1 : ℝ) * (s / bulkRoot s) * (s ^ 2 / (1 + s)) ^ a *
          parityRatio s ^ 2 * parityOdd a (parityRatio s) ^ 2) / 2 =
        (a + 1 : ℝ) * (s / bulkRoot s) *
          ((s ^ 2 / (1 + s)) ^ a *
            (parityEven a (parityRatio s) ^ 2 +
              parityRatio s ^ 2 * parityOdd a (parityRatio s) ^ 2)) := by ring
  rw [hfactor, parity_square_sum _ _ _ (parityRatio_pos hs ht).ne']
  obtain ⟨hm, hp⟩ := parity_square_quotients hs ht
  rw [hm, hp, bulkDensity, div_pow, div_pow, pow_succ (2 : ℝ)]
  ring

end ReflectionEntropy
