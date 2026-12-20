import Fischer

namespace ReflectionHarmonics

variable {d : ℕ}

/-- Contraction followed by multiplication by the radial square. -/
noncomputable def radialContract (d : ℕ) : Poly d →ₗ[ℂ] Poly d :=
  (Algebra.lmul ℂ (Poly d) (radius d)).comp (contract d)

theorem radialContract_apply (f : Poly d) :
    radialContract d f = radius d * contract d f := rfl

/-- The scalar of the algebraic operator on a radial lift of a harmonic polynomial. -/
theorem radialContract_of_harmonic {p q : ℕ} {h : Poly d}
    (hh : h ∈ Bidegree d p q) (hΔ : contract d h = 0) (j : ℕ) :
    radialContract d (radius d ^ j * h) =
      (j * (d + p + q + j - 1)) • (radius d ^ j * h) := by
  cases j with
  | zero => simp [radialContract_apply, hΔ]
  | succ j =>
    rw [radialContract_apply, contract_radius_pow_succ_of_harmonic hh hΔ j,
      ← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ,
      ← Algebra.mul_smul_comm, ← mul_assoc, ← pow_succ']
    simp

/-- In total bidegree `(n,n)`, the radial-contraction scalar is
`n(n+d-1) - k(k+d-1)` on the component lifted from harmonic degree `k`. -/
theorem radialContract_of_balanced_harmonic (hd : 0 < d) {k n : ℕ} (hk : k ≤ n) {h : Poly d}
    (hh : h ∈ Bidegree d k k) (hΔ : contract d h = 0) :
    radialContract d (radius d ^ (n - k) * h) =
      (n * (n + (d - 1)) - k * (k + (d - 1))) • (radius d ^ (n - k) * h) := by
  rw [radialContract_of_harmonic hh hΔ]
  have h₁ : d + k + k + (n - k) - 1 = n + (d - 1) + k := by omega
  rw [h₁]
  congr 1
  have hn : n = (n - k) + k := by omega
  have h₂ : n * (n + (d - 1)) =
      (n - k) * (n + (d - 1) + k) + k * (k + (d - 1)) := by
    calc
      n * (n + (d - 1)) = ((n - k) + k) * (((n - k) + k) + (d - 1)) :=
        congrArg (fun j : ℕ => j * (j + (d - 1))) hn
      _ = (n - k) * (((n - k) + k) + (d - 1) + k) + k * (k + (d - 1)) := by ring
      _ = _ := congrArg (fun j : ℕ => (n - k) * (j + (d - 1) + k) + k * (k + (d - 1))) hn.symm
  omega

theorem harmonicParameter_strictMono (d : ℕ) :
    StrictMono (fun k : ℕ => k * (k + (d - 1))) := by
  intro a b hab
  have hsq : a * a < b * b := Nat.mul_self_lt_mul_self hab
  have hmul := Nat.mul_le_mul_right (d - 1) hab.le
  simp only [Nat.mul_add]
  omega


end ReflectionHarmonics
