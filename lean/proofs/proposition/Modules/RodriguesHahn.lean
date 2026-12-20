import RodriguesQuotient
import RodriguesPairing

open Polynomial
open scoped BigOperators

namespace ReflectionEntropy

private theorem asc_eval_choose (r k : ℕ) :
    (ascPochhammer ℝ k).eval ((r : ℝ) + 1) =
      (k.factorial : ℝ) * ((r+k).choose k : ℝ) := by
  rw [← Nat.cast_succ, ← Nat.cast_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]

private theorem desc_eval_choose (r k : ℕ) :
    (descPochhammer ℝ k).eval (r : ℝ) =
      (k.factorial : ℝ) * (r.choose k : ℝ) := by
  rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]

theorem rodriguesDivisor_eval (a n r : ℕ) (hr : r ≤ n) :
    (rodriguesDivisor a n).eval (r : ℝ) =
      (-1:ℝ)^a * (a.factorial : ℝ) * ((n-r+a).choose a : ℝ) := by
  rw [rodriguesDivisor, eval_prod, mul_assoc, ← desc_eval_choose]
  rw [descPochhammer_eval_eq_prod_range]
  rw [← Finset.prod_range_reflect (fun b : ℕ => (n-r+a : ℕ) - (b : ℝ)) a]
  rw [show (-1:ℝ)^a = (∏ _ ∈ Finset.range a, (-1:ℝ)) by simp, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro b hb
  have hb' := Finset.mem_range.mp hb
  simp only [eval_sub, eval_X, eval_C]
  push_cast [Nat.cast_sub hr, Nat.cast_sub (show b ≤ a-1 by omega),
    Nat.cast_sub (show 1 ≤ a by omega)]
  ring

theorem rodriguesRaw_eval_nat (a n k r : ℕ) (hr : r ≤ n) :
    (rodriguesRaw a n k).eval (r : ℝ) =
      ((r+k).choose k : ℝ) * ((n-r+a).choose (a+k) : ℝ) := by
  rw [rodriguesRaw_eval, asc_eval_choose,
    show (n:ℝ)+(a:ℝ)-(r:ℝ) = ((n-r+a : ℕ):ℝ) by push_cast [Nat.cast_sub hr]; ring,
    desc_eval_choose]
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have hak : ((a+k).factorial : ℝ) ≠ 0 := by positivity
  field_simp

noncomputable def rodriguesSequence (a n k : ℕ) : ℤ →₀ ℝ :=
  Finsupp.indicator (Finset.Icc (0:ℤ) (n-k : ℤ))
    (fun r _ => (rodriguesRaw a n k).eval (r : ℝ))

private theorem rodriguesSequence_agrees (a n k : ℕ) (hk : k ≤ n) (r : ℤ)
    (hlo : -(k : ℤ) ≤ r) (hhi : r ≤ n) :
    rodriguesSequence a n k r = (rodriguesRaw a n k).eval (r : ℝ) := by
  by_cases h : r ∈ Finset.Icc (0:ℤ) (n-k : ℤ)
  · exact Finsupp.indicator_of_mem h _
  rw [rodriguesSequence, Finsupp.indicator_of_notMem h]
  simp only [Finset.mem_Icc, not_and_or, not_le] at h
  rcases h with h | h
  · let b : ℕ := (-r-1).toNat
    have hb : (b : ℤ) = -r-1 := Int.toNat_of_nonneg (by omega)
    have hbk : b < k := by omega
    have e : (r : ℝ)+1 = -(b : ℝ) := by exact_mod_cast (by omega : r+1 = -(b : ℤ))
    rw [rodriguesRaw_eval, e, ascPochhammer_eval_neg_coe_nat_of_lt hbk, mul_zero, zero_mul]
  · let b : ℕ := r.toNat
    have hb : (b : ℤ) = r := Int.toNat_of_nonneg (by omega)
    have hbn : b ≤ n := by omega
    have hz : n-b+a < a+k := by omega
    rw [← hb, Int.cast_natCast, rodriguesRaw_eval_nat a n k b hbn, Nat.choose_eq_zero_of_lt hz,
      Nat.cast_zero, mul_zero]

theorem rodriguesSequence_iter_agrees (a n k : ℕ) (hk : k ≤ n) (i : ℕ) (hi : i ≤ k)
    (r : ℤ) (hlo : (i : ℤ)-(k : ℤ) ≤ r) (hhi : r ≤ n) :
    (backward^[i] (rodriguesSequence a n k)) r =
      ((polynomialBackward^[i]) (rodriguesRaw a n k)).eval (r : ℝ) := by
  induction i generalizing r with
  | zero => exact rodriguesSequence_agrees a n k hk r (by omega) hhi
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', backward_apply,
      polynomialBackward_eval, ih (by omega) r (by omega) hhi,
      ih (by omega) (r-1) (by omega) (by omega)]
    simp

theorem rodriguesSequence_iter_support (a n k i : ℕ) :
    (backward^[i] (rodriguesSequence a n k)).support ⊆
      Finset.Icc (0:ℤ) (n-k+(i : ℤ)) := by
  induction i with
  | zero =>
    simpa [rodriguesSequence] using
      Finsupp.support_indicator_subset (s := Finset.Icc (0:ℤ) (n-k : ℤ))
        (f := fun r _ => (rodriguesRaw a n k).eval (r : ℝ))
  | succ i ih =>
    intro r hr
    by_contra h
    have hr0 : r ∉ (backward^[i] (rodriguesSequence a n k)).support := by
      intro hmem
      have hm := Finset.mem_Icc.mp (ih hmem)
      exact h (Finset.mem_Icc.mpr ⟨hm.1, by omega⟩)
    have hr1 : r-1 ∉ (backward^[i] (rodriguesSequence a n k)).support := by
      intro hmem
      have hm := Finset.mem_Icc.mp (ih hmem)
      exact h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    apply (Finsupp.mem_support_iff.mp hr)
    rw [Function.iterate_succ_apply', backward_apply, Finsupp.notMem_support_iff.mp hr0,
      Finsupp.notMem_support_iff.mp hr1, sub_zero]


end ReflectionEntropy
