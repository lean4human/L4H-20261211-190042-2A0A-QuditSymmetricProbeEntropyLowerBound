import Mathlib

open Polynomial
open scoped BigOperators

namespace ReflectionEntropy

noncomputable def polynomialBackward (p : ℝ[X]) : ℝ[X] :=
  p - p.comp (X - 1)

theorem polynomialBackward_eval (p : ℝ[X]) (x : ℝ) :
    (polynomialBackward p).eval x = p.eval x - p.eval (x-1) := by
  simp [polynomialBackward, Polynomial.eval_comp]

private theorem translate_natDegree (p : ℝ[X]) :
    (p.comp (X - 1)).natDegree = p.natDegree := by
  have h : (X - 1 : ℝ[X]).natDegree = 1 := by
    simpa using (Polynomial.natDegree_X_sub_C (R:=ℝ) (1:ℝ))
  rw [Polynomial.natDegree_comp, h, mul_one]

private theorem translate_leadingCoeff (p : ℝ[X]) :
    (p.comp (X - 1)).leadingCoeff = p.leadingCoeff := by
  have h : (X - 1 : ℝ[X]).natDegree = 1 := by
    simpa using (Polynomial.natDegree_X_sub_C (R:=ℝ) (1:ℝ))
  have hc : (X - 1 : ℝ[X]).leadingCoeff = 1 := by
    simpa using (Polynomial.monic_X_sub_C (1:ℝ)).leadingCoeff
  simp [Polynomial.leadingCoeff_comp (h ▸ Nat.one_ne_zero), hc]

theorem polynomialBackward_degree_lt (p : ℝ[X]) (hd : 0 < p.natDegree) :
    (polynomialBackward p).natDegree < p.natDegree := by
  have hne : p ≠ 0 := by intro h; simp [h] at hd
  by_cases hz : polynomialBackward p = 0
  · simpa [hz] using hd
  apply (Polynomial.natDegree_lt_iff_degree_lt hz).mpr
  have hq : p.comp (X-1) ≠ 0 := by
    intro h
    have he := translate_natDegree p
    simp [h] at he
    omega
  have he : p.degree = (p.comp (X-1)).degree := by
    rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hq,
      translate_natDegree]
  rw [← Polynomial.degree_eq_natDegree hne]
  exact Polynomial.degree_sub_lt_left he hne (translate_leadingCoeff p).symm

theorem polynomialBackward_of_constant (p : ℝ[X]) (hp : p.natDegree = 0) :
    polynomialBackward p = 0 := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero hp]
  simp [polynomialBackward]

theorem polynomialBackward_iter_degree_le (p : ℝ[X]) (k : ℕ) :
    ((polynomialBackward^[k]) p).natDegree ≤ p.natDegree-k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : ((polynomialBackward^[k]) p).natDegree = 0
    · simp [polynomialBackward_of_constant _ h]
    · have hlt := polynomialBackward_degree_lt ((polynomialBackward^[k]) p) (Nat.pos_of_ne_zero h)
      omega


end ReflectionEntropy
