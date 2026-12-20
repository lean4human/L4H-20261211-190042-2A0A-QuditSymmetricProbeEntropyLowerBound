import Mathlib

namespace ReflectionEntropy

/-- Backward finite difference on finitely supported integer-indexed sequences. -/
noncomputable def backward (g : ℤ →₀ ℝ) : ℤ →₀ ℝ :=
  g - Finsupp.mapDomain (Equiv.addRight (1:ℤ)) g

noncomputable def finitePair (g : ℤ →₀ ℝ) (f : ℤ → ℝ) : ℝ :=
  g.sum fun r u => u*f r

theorem backward_apply (g : ℤ →₀ ℝ) (r : ℤ) :
    backward g r = g r - g (r-1) := by
  unfold backward
  rw [Finsupp.sub_apply,Finsupp.mapDomain_equiv_apply]
  rfl

/-- Discrete summation by parts applies without endpoint terms to the
zero extension of the Rodrigues sequence. -/
theorem finitePair_backward (g : ℤ →₀ ℝ) (f : ℤ → ℝ) :
    finitePair (backward g) f = finitePair g (fun r => f r-f (r+1)) := by
  unfold backward finitePair
  rw [Finsupp.sum_sub_index (fun r a b => sub_mul a b (f r)),
      Finsupp.sum_mapDomain_index (fun r => zero_mul (f r))
        (fun r a b => add_mul a b (f r))]
  change g.sum (fun r u => u*f r)-g.sum (fun r u => u*f (r+1)) = _
  rw [← Finsupp.sum_sub]
  exact Finsupp.sum_congr fun _ _ => (mul_sub _ _ _).symm

theorem finitePair_const_mul (g : ℤ →₀ ℝ) (f : ℤ → ℝ) (c : ℝ) :
    finitePair g (fun r => c*f r) = c*finitePair g f := by
  unfold finitePair
  rw [Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ => by ring

/-- A test function with fixed eigenvalue for the backward adjoint gives an
exact coefficient after any number of finite differences. -/
theorem finitePair_iterate_of_eigen (g : ℤ →₀ ℝ) (f : ℤ → ℝ) (c : ℝ)
    (hf : ∀ r, f r-f (r+1)=c*f r) (k : ℕ) :
    finitePair (backward^[k] g) f = c^k * finitePair g f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',finitePair_backward,show (fun r => f r-f (r+1)) =
      (fun r => c*f r) from funext hf,finitePair_const_mul,ih,pow_succ]
    ring

noncomputable def alternating (r : ℤ) : ℝ := (-1:ℝ)^r

theorem alternating_succ (r : ℤ) : alternating (r+1) = -alternating r := by
  unfold alternating
  rw [zpow_add₀ (by norm_num : (-1:ℝ)≠0),zpow_one,mul_neg_one]

/-- The alternating Rodrigues overlap has the exact multiplier (2^k). -/
theorem alternating_rodrigues_overlap (g : ℤ →₀ ℝ) (k : ℕ) :
    finitePair (backward^[k] g) alternating = 2^k * finitePair g alternating :=
  finitePair_iterate_of_eigen g alternating 2
    (fun r => by rw [alternating_succ]; ring) k

end ReflectionEntropy
