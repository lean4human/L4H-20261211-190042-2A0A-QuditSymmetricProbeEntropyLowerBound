import PolynomialBackward

open Polynomial
open scoped BigOperators

namespace ReflectionEntropy

theorem polynomialBackward_iter_eval_zero_of_range (p : ℝ[X]) (x : ℝ) (k : ℕ)
    (h : ∀ j : ℕ, j ≤ k → p.eval (x - j) = 0) :
    ((polynomialBackward^[k]) p).eval x = 0 := by
  induction k generalizing x with
  | zero => simpa using h 0 (by omega)
  | succ k ih =>
    rw [Function.iterate_succ_apply', polynomialBackward_eval,
      ih x (fun j hj => h j (by omega)), ih (x-1) ?_, sub_zero]
    intro j hj
    rw [show x - 1 - (j : ℝ) = x - ((j+1 : ℕ) : ℝ) by push_cast; ring]
    exact h (j+1) (by omega)

noncomputable def rodriguesRaw (a n k : ℕ) : ℝ[X] :=
  C (((k.factorial : ℝ) * ((a+k).factorial : ℝ))⁻¹) *
    ((ascPochhammer ℝ k).comp (X+1)) *
    ((descPochhammer ℝ (a+k)).comp (C ((n : ℝ)+a) - X))

theorem rodriguesRaw_eval (a n k : ℕ) (x : ℝ) :
    (rodriguesRaw a n k).eval x =
      ((k.factorial : ℝ) * ((a+k).factorial : ℝ))⁻¹ *
        (ascPochhammer ℝ k).eval (x+1) * (descPochhammer ℝ (a+k)).eval ((n : ℝ)+a-x) := by
  simp [rodriguesRaw, Polynomial.eval_comp]

theorem rodrigues_repeated_root (a n k b : ℕ) (hb : b<a) :
    IsRoot ((polynomialBackward^[k]) (rodriguesRaw a n k)) ((n:ℝ)+(b+1:ℕ)) := by
  apply polynomialBackward_iter_eval_zero_of_range
  intro j hj
  rw [rodriguesRaw_eval]
  have he : (n : ℝ) + a - ((n:ℝ)+((b+1:ℕ):ℝ)-(j:ℝ)) =
      ((a-(b+1)+j : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub (show b+1 ≤ a by omega)]
    ring
  rw [he, descPochhammer_eval_coe_nat_of_lt (by omega : a-(b+1)+j<a+k), mul_zero]

theorem rodrigues_weight_dvd (a n k : ℕ) :
    (∏ b ∈ Finset.range a, (X - C ((n:ℝ)+(b+1:ℕ)))) ∣
      (polynomialBackward^[k]) (rodriguesRaw a n k) := by
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ h
    apply Polynomial.pairwise_coprime_X_sub_C
      (s:=fun u : ℕ => (n:ℝ)+(u+1:ℕ)) _ h
    intro x y hxy
    push_cast at hxy
    exact_mod_cast (by linarith : (x:ℝ)=(y:ℝ))
  · intro i hi
    exact Polynomial.dvd_iff_isRoot.mpr (rodrigues_repeated_root a n k i (Finset.mem_range.mp hi))


end ReflectionEntropy
