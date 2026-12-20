import RodriguesHahn
import CoefficientPrefactor

open Polynomial
open scoped BigOperators

namespace ReflectionEntropy

noncomputable def occupationWeight (a n r : ℕ) : ℝ := ((n-r+a).choose a : ℝ)

private theorem real_sum_int_interval (n : ℕ) (f : ℤ → ℝ) :
    (∑ r ∈ Finset.Icc (0:ℤ) (n:ℤ), f r) =
      ∑ r ∈ Finset.range (n+1), f (r:ℤ) := by
  symm
  apply Finset.sum_bij (fun (i : ℕ) _ => (i:ℤ))
  · intro r hr
    have hh := Finset.mem_range.mp hr
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro r _ s _ h
    exact_mod_cast h
  · intro i hi
    have hs := Finset.mem_Icc.mp hi
    refine ⟨i.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg hs.1⟩
  · intros
    rfl

theorem rodrigues_weighted_polynomial (a n k : ℕ) (hk : k ≤ n) :
    ∃ Q : ℝ[X], Q.natDegree = k ∧
      Q.leadingCoeff = (-1:ℝ)^k * (a.factorial:ℝ) * ((a+2*k).factorial : ℝ) /
        ((k.factorial : ℝ) * ((a+k).factorial : ℝ)^2) ∧
      ∀ r : ℕ, r ≤ n → (backward^[k] (rodriguesSequence a n k)) (r:ℤ) =
        occupationWeight a n r * Q.eval (r:ℝ) := by
  obtain ⟨p, hp, hpd, hpl⟩ := rodrigues_quotient a n k
  let c : ℝ := (-1:ℝ)^a * (a.factorial:ℝ)
  have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
  refine ⟨C c*p, by rw [natDegree_C_mul hc, hpd], ?_, ?_⟩
  · rw [leadingCoeff_mul, leadingCoeff_C, hpl]
    have hh : (-1:ℝ)^a * (-1:ℝ)^a = 1 := by
      rw [← mul_pow]
      norm_num
    simp only [c, pow_add, mul_div_assoc']
    rw [show (-1:ℝ)^a * (a.factorial:ℝ) * ((-1:ℝ)^a * (-1:ℝ)^k *
      ((a+2*k).factorial:ℝ)) = ((-1:ℝ)^a * (-1:ℝ)^a) * (-1:ℝ)^k *
        (a.factorial:ℝ) * ((a+2*k).factorial:ℝ) by ring, hh, one_mul]
  · intro r hr
    rw [rodriguesSequence_iter_agrees a n k hk k le_rfl (r:ℤ) (by omega) (by omega),
      Int.cast_natCast, hp, eval_mul, rodriguesDivisor_eval a n r hr, eval_mul, eval_C]
    unfold occupationWeight c
    ring

theorem rodrigues_finite_pair (a n k : ℕ) (Q : ℝ[X])
    (hQ : ∀ r : ℕ, r ≤ n → (backward^[k] (rodriguesSequence a n k)) (r:ℤ) =
      occupationWeight a n r * Q.eval (r:ℝ)) (f : ℤ → ℝ) :
    finitePair (backward^[k] (rodriguesSequence a n k)) f =
      ∑ r ∈ Finset.range (n+1), occupationWeight a n r * Q.eval (r:ℝ) * f (r:ℤ) := by
  unfold finitePair
  have hs := rodriguesSequence_iter_support a n k k
  rw [sub_add_cancel] at hs
  rw [Finsupp.sum_of_support_subset _ hs _ (fun r _ => zero_mul (f r)),
    real_sum_int_interval]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [hQ r (by have h := Finset.mem_range.mp hr; omega)]

theorem rodrigues_mean_pair (a n k : ℕ) (hk : k ≤ n) (f : ℤ → ℝ) :
    finitePair (rodriguesSequence a n k) f =
      ∑ r ∈ Finset.range (n-k+1),
        ((r+k).choose k : ℝ) * ((n-r+a).choose (a+k) : ℝ) * f (r:ℤ) := by
  unfold finitePair
  have hs := Finsupp.support_indicator_subset
    (s:=Finset.Icc (0:ℤ) (n-k : ℤ))
    (f:=fun r _ => (rodriguesRaw a n k).eval (r : ℝ))
  change (rodriguesSequence a n k).support ⊆ _ at hs
  rw [← Int.natCast_sub hk] at hs
  rw [Finsupp.sum_of_support_subset _ hs _ (fun r _ => zero_mul (f r)),
    real_sum_int_interval]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' := Finset.mem_range.mp hr
  have hm : (r:ℤ) ∈ Finset.Icc (0:ℤ) (n-k : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [rodriguesSequence, Finsupp.indicator_of_mem hm, Int.cast_natCast,
    rodriguesRaw_eval_nat a n k r (by omega)]

theorem rodriguesSequence_mass (a n k : ℕ) (hk : k ≤ n) :
    (rodriguesSequence a n k).sum (fun _ v => v) =
      ((n+k+a+1).choose (a+2*k+1) : ℝ) := by
  calc
    _ = finitePair (rodriguesSequence a n k) (fun _ => 1) := by simp [finitePair]
    _ = _ := by
      rw [rodrigues_mean_pair a n k hk]
      simp only [mul_one]
      let F := fun (j : ℕ) => (PowerSeries.invOneSubPow ℝ (j+1)).val
      have hF (j r : ℕ) : PowerSeries.coeff r (F j) = ((j+r).choose j : ℝ) := by
        simp [F, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
      have hmul : F k * F (a+k) = F (a+2*k+1) := by
        unfold F
        rw [← Units.val_mul, ← PowerSeries.invOneSubPow_add]
        congr 2
        omega
      have hh := congrArg (PowerSeries.coeff (R:=ℝ) (n-k)) hmul
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        hF] at hh
      simp only [hF] at hh
      calc
        _ = ∑ r ∈ Finset.range (n-k+1),
            ((k+r).choose k : ℝ) * ((a+k+(n-k-r)).choose (a+k) : ℝ) := by
          apply Finset.sum_congr rfl
          intro r hr
          have hr' := Finset.mem_range.mp hr
          rw [Nat.add_comm r k, show n-r+a = a+k+(n-k-r) by omega]
        _ = _ := by
          simpa only [show a+2*k+1+(n-k)=n+k+a+1 by omega] using hh


end ReflectionEntropy
