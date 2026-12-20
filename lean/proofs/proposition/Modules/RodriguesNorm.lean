import RodriguesWeighted

open Polynomial
open scoped BigOperators

namespace ReflectionEntropy

theorem rodrigues_orthogonality_sum (a n k : ℕ) {Q p : ℝ[X]}
    (hQ : ∀ r : ℕ, r ≤ n → (backward^[k] (rodriguesSequence a n k)) (r:ℤ) =
      occupationWeight a n r * Q.eval (r:ℝ)) (hp : p.natDegree < k) :
    (∑ r ∈ Finset.range (n+1),
      occupationWeight a n r * Q.eval (r:ℝ) * p.eval (r:ℝ)) = 0 := by
  have h := rodrigues_orthogonal (rodriguesSequence a n k) p hp
  simpa only [rodrigues_finite_pair a n k Q hQ, Int.cast_natCast] using h

theorem rodrigues_norm_sum (a n k : ℕ) (hk : k ≤ n) (Q : ℝ[X])
    (hdegr : Q.natDegree = k)
    (hlead : Q.leadingCoeff = (-1:ℝ)^k * (a.factorial:ℝ) * ((a+2*k).factorial : ℝ) /
        ((k.factorial : ℝ) * ((a+k).factorial : ℝ)^2))
    (hQ : ∀ r : ℕ, r ≤ n → (backward^[k] (rodriguesSequence a n k)) (r:ℤ) =
      occupationWeight a n r * Q.eval (r:ℝ)) :
    (∑ r ∈ Finset.range (n+1), occupationWeight a n r * (Q.eval (r:ℝ))^2) =
      candidateNorm a n k := by
  have h := rodrigues_top_pairing (rodriguesSequence a n k) Q hdegr
  rw [rodrigues_finite_pair a n k Q hQ, hlead, rodriguesSequence_mass a n k hk,
    Nat.cast_choose ℝ (by omega : a+2*k+1 ≤ n+k+a+1),
    show n+k+a+1-(a+2*k+1)=n-k by omega,
    show a+2*k+1=(a+2*k)+1 by omega] at h
  have hh : (-1:ℝ)^k * (-1:ℝ)^k = 1 := by rw [← mul_pow]; norm_num
  have hh' : ((a+2*k + 1 : ℕ) : ℝ) = 2*(k:ℝ)+a+1 := by exact (by push_cast; linarith)
  have hn : (∑ r ∈ Finset.range (n+1), occupationWeight a n r * (Q.eval (r:ℝ))^2) =
      ∑ r ∈ Finset.range (n+1), occupationWeight a n r * Q.eval (r:ℝ) *
        Q.eval ((r:ℤ):ℝ) := by
    apply Finset.sum_congr rfl
    intro r _
    rw [Int.cast_natCast]
    ring
  rw [hn, h, candidateNorm]
  have hf (r : ℕ) : (r.factorial:ℝ) ≠ 0 := by positivity
  have hpos : (2*(k:ℝ)+a+1) ≠ 0 := by positivity
  rw [Nat.factorial_succ (a+2*k), Nat.cast_mul, hh']
  field_simp [hf, hpos]
  ring_nf at hh ⊢
  rw [hh]

theorem rodrigues_overlap_sum (a n k : ℕ) (hk : k ≤ n) (Q : ℝ[X])
    (hQ : ∀ r : ℕ, r ≤ n → (backward^[k] (rodriguesSequence a n k)) (r:ℤ) =
      occupationWeight a n r * Q.eval (r:ℝ)) :
    (∑ r ∈ Finset.range (n+1), occupationWeight a n r * Q.eval (r:ℝ) * (-1:ℝ)^r) =
      2^k * ∑ r ∈ Finset.range (n-k+1), ((r+k).choose k : ℝ) *
        ((n-r+a).choose (a+k) : ℝ) * (-1:ℝ)^r := by
  have h := alternating_rodrigues_overlap (rodriguesSequence a n k) k
  rw [rodrigues_finite_pair a n k Q hQ, rodrigues_mean_pair a n k hk] at h
  simpa only [alternating, zpow_natCast] using h


end ReflectionEntropy
