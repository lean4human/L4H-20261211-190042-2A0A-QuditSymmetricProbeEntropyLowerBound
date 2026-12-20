import RodriguesNorm
import OccupationCount

open Finset
open scoped BigOperators

namespace ReflectionEntropy

noncomputable def bernsteinTransform (n : ℕ) (v : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ r ∈ range (n+1), v r * (n.choose r : ℝ) * t^r * (1-t)^(n-r)

theorem bernstein_choose (n j : ℕ) (hj : j ≤ n) (t : ℝ) :
    bernsteinTransform n (fun r => (r.choose j : ℝ)) t =
      (n.choose j : ℝ) * t^j := by
  unfold bernsteinTransform
  have hsum :
      (∑ r ∈ range (n+1), (r.choose j : ℝ) * (n.choose r : ℝ) * t^r * (1-t)^(n-r)) =
        ∑ s ∈ range (n-j+1), ((s+j).choose j : ℝ) * (n.choose (s+j) : ℝ) *
          t^(s+j) * (1-t)^(n-(s+j)) := by
    rw [← sum_filter_of_ne (p := fun r => j ≤ r) (by
      intro r _ h
      by_contra hn
      exact h (by simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hn)]))]
    symm
    apply sum_bij (fun s _ => s+j)
    · intro s hs
      have hs' := mem_range.mp hs
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
    · intro x _ y _ h
      omega
    · intro r hr
      obtain ⟨hr,hrj⟩ := mem_filter.mp hr
      refine ⟨r-j, mem_range.mpr (by have h := mem_range.mp hr; omega), by omega⟩
    · intros
      rfl
  rw [hsum]
  have hpow : (∑ s ∈ range (n-j+1), ((n-j).choose s : ℝ) *
      t^s * (1-t)^(n-j-s)) = 1 := by
    have he := add_pow t (1-t) (n-j)
    rw [show t + (1-t) = 1 by ring, one_pow] at he
    refine Eq.trans ?_ he.symm
    apply sum_congr rfl
    intro s _
    ring
  conv_rhs => rw [← mul_one ((n.choose j : ℝ) * t^j), ← hpow, mul_sum]
  apply sum_congr rfl
  intro s _
  have hchoose := congrArg (fun r : ℕ => (r:ℝ))
    (Nat.choose_mul (n:=n) (k:=s+j) (s:=j) (by omega))
  push_cast at hchoose
  rw [Nat.add_sub_cancel s j] at hchoose
  rw [pow_add, show n-(s+j)=n-j-s by omega]
  calc
    _ = ((n.choose (s+j) : ℝ) * ((s+j).choose j : ℝ)) * t^s * t^j *
        (1-t)^(n-j-s) := by ring
    _ = _ := by rw [hchoose]; ring


end ReflectionEntropy
