import DiscreteSummation

namespace ReflectionEntropy

/-- Iterating summation by parts moves backward differences from the sequence
to forward differences of the test function, including the sign. -/
theorem finitePair_iterate_forward (g : ℤ →₀ ℝ) (f : ℝ → ℝ) (k : ℕ) :
    finitePair (backward^[k] g) (fun r => f (r:ℝ)) =
      (-1:ℝ)^k*finitePair g (fun r => ((fwdDiff (1:ℝ))^[k] f) (r:ℝ)) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',finitePair_backward]
    have h : (fun r : ℤ => f (r:ℝ)-f ((r+1:ℤ):ℝ)) =
        fun r : ℤ => (-1:ℝ)*fwdDiff 1 f (r:ℝ) := by
      funext r
      simp [fwdDiff]
    rw [h,finitePair_const_mul,ih,Function.iterate_succ_apply,pow_succ]
    ring

/-- The finite Rodrigues pairing vanishes against every lower-degree polynomial. -/
theorem rodrigues_orthogonal {k : ℕ} (g : ℤ →₀ ℝ) (p : Polynomial ℝ) (hp : p.natDegree < k) :
    finitePair (backward^[k] g) (fun r => p.eval (r:ℝ)) = 0 := by
  rw [finitePair_iterate_forward g p.eval k,p.fwdDiff_iter_eq_zero_of_degree_lt hp]
  simp [finitePair]

/-- At exactly the Rodrigues degree, the pairing is the leading coefficient
times the signed factorial and the mass of the original sequence. -/
theorem rodrigues_top_pairing {k : ℕ} (g : ℤ →₀ ℝ) (p : Polynomial ℝ) (hp : p.natDegree = k) :
    finitePair (backward^[k] g) (fun r => p.eval (r:ℝ)) =
      (-1:ℝ)^k * (k.factorial:ℝ) * p.leadingCoeff * g.sum (fun _ v => v) := by
  subst k
  rw [finitePair_iterate_forward g p.eval p.natDegree,p.fwdDiff_iter_degree_eq_factorial]
  unfold finitePair
  simp only [Pi.smul_apply,Pi.natCast_apply,smul_eq_mul]
  rw [Finsupp.mul_sum]
  rw [Finsupp.mul_sum]
  apply Finsupp.sum_congr
  intro r hr
  ring

end ReflectionEntropy
