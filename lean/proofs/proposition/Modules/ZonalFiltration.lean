import ZonalSymbol
import ZonalLift
import PhysicalFixedLine

open Matrix Polynomial ReflectionHarmonics
open scoped BigOperators InnerProductSpace

namespace ReflectionEntropy

theorem bernstein_polynomial_degree (n k : ℕ) (hk : k ≤ n) (P : ℝ[X])
    (hP : P.natDegree ≤ k) :
    ∃ Q : ℝ[X], Q.natDegree ≤ k ∧ ∀ t : ℝ,
      bernsteinTransform n (fun r => P.eval (r:ℝ)) t = Q.eval t := by
  induction k generalizing P with
  | zero =>
    let a := P.coeff 0
    have he : P = C a := eq_C_of_natDegree_le_zero hP
    refine ⟨C a, by simp, fun t => ?_⟩
    have hzero := bernstein_choose n 0 (Nat.zero_le n) t
    rw [he, eval_C]
    simp only [bernsteinTransform, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero,
      mul_one] at hzero
    unfold bernsteinTransform
    simp only [eval_C]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    simp only [← mul_assoc]
    rw [hzero, mul_one]
  | succ k ih =>
    let a := P.coeff (k+1)
    let B := descPochhammer ℝ (k+1)
    let R := P - C a * B
    have hBd : B.natDegree = k+1 := descPochhammer_natDegree ℝ _
    have hBlead : B.coeff (k+1) = 1 := by
      rw [← hBd, coeff_natDegree]
      exact (monic_descPochhammer ℝ _).leadingCoeff
    have hR : R.natDegree ≤ k := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro l hl
      have ha : k+1 ≤ l := by omega
      rcases eq_or_lt_of_le ha with he | he
      · subst l
        simp [R, a, coeff_C_mul, hBlead]
      · rw [show R = P - C a * B from rfl, coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hP.trans_lt he),
          coeff_eq_zero_of_natDegree_lt (hBd.trans_lt he), mul_zero, sub_zero]
    obtain ⟨Q,hQ,hrel⟩ := ih (by omega) R hR
    let T := Q + C (a * ((k+1).factorial:ℝ) * (n.choose (k+1):ℝ)) * X^(k+1)
    have hT : T.natDegree ≤ k+1 := by
      change (Q + C _ * X^(k+1)).natDegree ≤ k+1
      apply (natDegree_add_le _ _).trans
      apply max_le (by omega)
      exact (natDegree_C_mul_X_pow_le _ _)
    refine ⟨T,hT,fun t => ?_⟩
    have hPval (r : ℕ) : P.eval (r:ℝ) = R.eval (r:ℝ) +
      a*((k+1).factorial:ℝ)*(r.choose (k+1):ℝ) := by
      have hh : B.eval (r:ℝ) = ((k+1).factorial:ℝ)*(r.choose (k+1):ℝ) := by
        rw [show B = descPochhammer ℝ (k+1) from rfl, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
          Nat.cast_mul]
      simp only [R, eval_sub, eval_mul, eval_C, hh]
      ring
    calc
      _ = bernsteinTransform n (fun r => R.eval (r:ℝ)) t +
          (a*((k+1).factorial:ℝ))*bernsteinTransform n (fun r => (r.choose (k+1):ℝ)) t := by
        unfold bernsteinTransform
        simp_rw [hPval, add_mul, Finset.sum_add_distrib]
        rw [Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro r _
        ring
      _ = _ := by rw [hrel, bernstein_choose n (k+1) hk, show T = Q + C _ * X^(k+1) from rfl, eval_add, eval_mul, eval_C, eval_pow, eval_X]; ring

theorem physicalZonal_in_filtration {d n k : ℕ} (hk : k ≤ n) (i : Fin d) (P : ℝ[X])
    (hP : P.natDegree ≤ k) :
    physicalSphereMap d n (WithLp.toLp 2 (zonalVector (n:=n) i (fun r => ((P.eval (r:ℝ) : ℝ):ℂ)))) ∈
      spherePolynomials d k := by
  obtain ⟨Q,hQ,hrel⟩ := bernstein_polynomial_degree n k hk P hP
  let Qc := Q.map Complex.ofRealHom
  have hQc : Qc.natDegree ≤ k := natDegree_map_le.trans hQ
  have h := coordinatePolynomial_mem i k Qc hQc
  convert h using 1
  funext v
  rw [physicalSphereMap_eval, physicalSymbol_zonal_bernstein]
  have he := congrArg Complex.ofReal (hrel (Complex.normSq (v.val i)))
  unfold bernsteinTransform at he
  push_cast at he
  rw [show Qc = Q.map Complex.ofRealHom from rfl, eval_map, ← Complex.ofRealHom_eq_coe, Polynomial.eval₂_hom Complex.ofRealHom]
  exact he


end ReflectionEntropy
