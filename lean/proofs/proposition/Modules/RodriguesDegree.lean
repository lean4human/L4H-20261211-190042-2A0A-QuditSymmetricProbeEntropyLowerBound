import RodriguesPolynomial
import PolynomialBackwardCoeff

open Polynomial
open scoped BigOperators

namespace ReflectionEntropy

noncomputable def rodriguesDivisor (a n : ℕ) : ℝ[X] :=
  ∏ b ∈ Finset.range a, (X - C ((n:ℝ)+(b+1:ℕ)))

theorem rodriguesDivisor_monic (a n : ℕ) : (rodriguesDivisor a n).Monic :=
  monic_prod_X_sub_C (fun b => (n:ℝ)+(b+1:ℕ)) _

theorem rodriguesDivisor_degree (a n : ℕ) : (rodriguesDivisor a n).natDegree = a := by
  rw [rodriguesDivisor, natDegree_prod_of_monic _ _ (fun b _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rfl

private theorem raw_composition_degrees (a n k : ℕ) :
    ((ascPochhammer ℝ k).comp (X+1)).natDegree=k ∧
    ((descPochhammer ℝ (a+k)).comp (C ((n:ℝ)+a)-X)).natDegree=a+k := by
  have hplus : (X+1 : ℝ[X]).natDegree=1 := by simp
  have hminus : (C ((n:ℝ)+a)-X).natDegree=1 := by
    rw [← neg_sub, natDegree_neg, natDegree_X_sub_C]
  simp only [natDegree_comp, hplus, hminus, mul_one, ascPochhammer_natDegree, descPochhammer_natDegree, and_self]

private theorem raw_composition_leads (a n k : ℕ) :
    ((ascPochhammer ℝ k).comp (X+1)).leadingCoeff=1 ∧
    ((descPochhammer ℝ (a+k)).comp (C ((n:ℝ)+a)-X)).leadingCoeff=(-1:ℝ)^(a+k) := by
  have hplus : (X+1 : ℝ[X]).natDegree=1 := by simp
  have hminus : (C ((n:ℝ)+a)-X).natDegree=1 := by
    rw [← neg_sub, natDegree_neg, natDegree_X_sub_C]
  have hlplus : (X+1 : ℝ[X]).leadingCoeff=1 := by
    simpa using (monic_X_add_C (1:ℝ)).leadingCoeff
  have hlminus : (C ((n:ℝ)+a)-X).leadingCoeff=(-1:ℝ) := by
    rw [← neg_sub, leadingCoeff_neg, (monic_X_sub_C _).leadingCoeff]
  constructor
  · rw [leadingCoeff_comp (q := (X+1 : ℝ[X])) (hplus ▸ Nat.one_ne_zero),
      hlplus, (monic_ascPochhammer ℝ k).leadingCoeff, one_pow, mul_one]
  · rw [leadingCoeff_comp (q := (C ((n:ℝ)+a)-X)) (hminus ▸ Nat.one_ne_zero),
      hlminus, (monic_descPochhammer ℝ (a+k)).leadingCoeff, descPochhammer_natDegree, one_mul]

theorem rodriguesRaw_lead (a n k : ℕ) :
    (rodriguesRaw a n k).leadingCoeff =
      (-1:ℝ)^(a+k) / ((k.factorial:ℝ)*((a+k).factorial:ℝ)) := by
  obtain ⟨h₁,h₂⟩ := raw_composition_leads a n k
  simp only [rodriguesRaw, leadingCoeff_mul, leadingCoeff_C, h₁,h₂,mul_one]
  ring

theorem rodriguesRaw_degree (a n k : ℕ) :
    (rodriguesRaw a n k).natDegree = a+2*k := by
  obtain ⟨h₁,h₂⟩ := raw_composition_degrees a n k
  obtain ⟨hl₁,hl₂⟩ := raw_composition_leads a n k
  have hn₁ : ((ascPochhammer ℝ k).comp (X+1)) ≠ 0 :=
    leadingCoeff_ne_zero.mp (by rw [hl₁]; norm_num)
  have hn₂ : ((descPochhammer ℝ (a+k)).comp (C ((n:ℝ)+a)-X)) ≠ 0 :=
    leadingCoeff_ne_zero.mp (by rw [hl₂]; positivity)
  have hfactor : ((((k.factorial:ℝ) * ((a+k).factorial:ℝ))⁻¹) : ℝ) ≠ 0 :=
    inv_ne_zero (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero k)
      (by exact_mod_cast Nat.factorial_ne_zero (a+k)))
  rw [rodriguesRaw, natDegree_mul (mul_ne_zero (C_ne_zero.mpr hfactor) hn₁) hn₂,
    natDegree_C_mul hfactor, h₁,h₂]
  omega


end ReflectionEntropy
