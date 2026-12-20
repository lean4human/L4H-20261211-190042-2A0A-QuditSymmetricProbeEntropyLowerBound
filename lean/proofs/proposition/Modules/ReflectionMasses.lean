import RodriguesNorm
import SignedCoefficient

open Polynomial
open scoped BigOperators

namespace ReflectionEntropy

/-- The algebraic component of the reflection mass calculation in the weighted
occupation basis. The Hilbert–Schmidt scalar product uses these weights. -/
theorem reflection_weighted_coefficients (a n k : ℕ) (ha : 0 < a) (hk : k ≤ n) :
    ∃ Q : ℝ[X], Q.natDegree = k ∧
      (∀ p : ℝ[X], p.natDegree < k →
        (∑ r ∈ Finset.range (n+1),
          occupationWeight a n r * Q.eval (r:ℝ) * p.eval (r:ℝ)) = 0) ∧
      (∑ r ∈ Finset.range (n+1),
        occupationWeight a n r * (Q.eval (r:ℝ))^2) = candidateNorm a n k ∧
      (∑ r ∈ Finset.range (n+1),
        occupationWeight a n r * Q.eval (r:ℝ) * (-1:ℝ)^r) =
        2^k * finiteCoefficient a k ((n-k)/2) ((n-k)%2) := by
  obtain ⟨Q, hdeg, hlead, heval⟩ := rodrigues_weighted_polynomial a n k hk
  refine ⟨Q, hdeg, fun p hlow => rodrigues_orthogonality_sum a n k heval hlow,
    rodrigues_norm_sum a n k hk Q hdeg hlead heval, ?_⟩
  rw [rodrigues_overlap_sum a n k hk Q heval, signed_convolution_eq_finiteCoefficient a n k ha hk]

theorem reflection_weighted_masses (a n k : ℕ) (ha : 0 < a) (hk : k ≤ n) :
    ∃ Q : ℝ[X], Q.natDegree = k ∧
      (∀ p : ℝ[X], p.natDegree < k →
        (∑ r ∈ Finset.range (n+1),
          occupationWeight a n r * Q.eval (r:ℝ) * p.eval (r:ℝ)) = 0) ∧
      (∑ r ∈ Finset.range (n+1),
        occupationWeight a n r * Q.eval (r:ℝ) * (-1:ℝ)^r)^2 /
      (candidateDimension a n * ∑ r ∈ Finset.range (n+1),
        occupationWeight a n r * (Q.eval (r:ℝ))^2) = candidateWeight a n k := by
  obtain ⟨Q, hdeg, horth, hnorm, hoverlap⟩ := reflection_weighted_coefficients a n k ha hk
  refine ⟨Q, hdeg, horth, ?_⟩
  rw [hoverlap, hnorm, candidateWeight, mul_pow, ← pow_mul, Nat.mul_comm k 2, pow_mul]
  norm_num


end ReflectionEntropy
