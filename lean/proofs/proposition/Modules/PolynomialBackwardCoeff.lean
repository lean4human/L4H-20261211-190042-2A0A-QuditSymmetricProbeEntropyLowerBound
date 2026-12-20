import PolynomialBackward

open Polynomial

namespace ReflectionEntropy

theorem polynomialBackward_iter_eval (p : ℝ[X]) (k : ℕ) (x : ℝ) :
    ((polynomialBackward^[k]) p).eval x =
      ((fwdDiff (1:ℝ))^[k] p.eval) (x-(k:ℝ)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', polynomialBackward_eval, ih, ih,
      Function.iterate_succ_apply', fwdDiff, Nat.cast_succ]
    rw [show x - (↑k + 1) + 1 = x - (k:ℝ) by ring,
      show x - (↑k + 1) = x - 1 - (k:ℝ) by ring]

theorem forwardDiff_eval_of_degree_le (p : ℝ[X]) (m : ℕ) (hm : p.natDegree ≤ m) :
    ((fwdDiff (1:ℝ))^[m] p.eval) =
      fun _ => (m.factorial:ℝ) * p.coeff m := by
  rcases lt_or_eq_of_le hm with hlt | rfl
  · rw [p.fwdDiff_iter_eq_zero_of_degree_lt hlt, Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    ext x
    simp
  · rw [p.fwdDiff_iter_degree_eq_factorial, Polynomial.coeff_natDegree]
    funext x
    simp [mul_comm]

theorem polynomialBackward_iter_top (p : ℝ[X]) (k : ℕ) (hk : k ≤ p.natDegree) :
    (((polynomialBackward^[k]) p).coeff (p.natDegree-k)) *
      ((p.natDegree-k).factorial : ℝ) =
      p.leadingCoeff * (p.natDegree.factorial : ℝ) := by
  let m := p.natDegree-k
  have hdeg : ((polynomialBackward^[k]) p).natDegree ≤ m :=
    polynomialBackward_iter_degree_le p k
  have h := congrFun (forwardDiff_eval_of_degree_le ((polynomialBackward^[k]) p) m hdeg) 0
  have heval : ((polynomialBackward^[k]) p).eval =
      fun x => ((fwdDiff (1:ℝ))^[k] p.eval) (x+(-(k:ℝ))) := by
    funext x
    simpa only [sub_eq_add_neg] using polynomialBackward_iter_eval p k x
  rw [heval, fwdDiff_iter_comp_add, ← Function.iterate_add_apply,
    show m+k=p.natDegree by exact Nat.sub_add_cancel hk,
    forwardDiff_eval_of_degree_le p p.natDegree le_rfl, Polynomial.coeff_natDegree] at h
  calc
    _ = (m.factorial : ℝ) * ((polynomialBackward^[k]) p).coeff m := mul_comm _ _
    _ = _ := by simpa only [mul_comm] using h.symm


end ReflectionEntropy
