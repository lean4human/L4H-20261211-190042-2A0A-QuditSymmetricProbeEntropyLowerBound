import FischerPairing
import ContractionCovariance
import PhysicalSymbol
import Mathlib.Analysis.InnerProductSpace.Spectrum

open MvPolynomial
open scoped InnerProductSpace

namespace ReflectionHarmonics

variable {d p q n : ℕ}

theorem star_symbolWeight (s : OccupationPair d p q) : star (symbolWeight s) = symbolWeight s := by
  simp [symbolWeight, occupationFactor]

theorem symbolWeight_sq_mul_exponentFactorial (s : OccupationPair d p q) :
    symbolWeight s ^ 2 * exponentFactorial (occupationExponent d p q s).val =
      (p.factorial : ℂ) * (q.factorial : ℂ) := by
  unfold exponentFactorial
  rw [Fintype.prod_sum_type]
  simp only [occupationExponent_inl, occupationExponent_inr, symbolWeight, mul_pow]
  let a : ℝ := ∏ i : Fin d, (((s.1 : Multiset (Fin d)).count i).factorial : ℝ)
  let b : ℝ := ∏ i : Fin d, (((s.2 : Multiset (Fin d)).count i).factorial : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hcast {k : ℕ} (u : Sym (Fin d) k) :
      (∏ i : Fin d, (((u : Multiset (Fin d)).count i).factorial : ℂ)) =
        Complex.ofReal (∏ i : Fin d, (((u : Multiset (Fin d)).count i).factorial : ℝ)) := by
    rw [Complex.ofReal_prod]
    simp
  rw [hcast s.1, hcast s.2]
  simp only [occupationFactor, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  rw [← Complex.ofReal_natCast p.factorial, ← Complex.ofReal_natCast q.factorial, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  change (Real.sqrt ((p.factorial : ℝ) / a)) ^ 2 *
    (Real.sqrt ((q.factorial : ℝ) / b)) ^ 2 * (a * b) = (p.factorial : ℝ) * (q.factorial : ℝ)
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp

theorem fischerPair_symbol (x y : OccupationPair d p q → ℂ) :
    fischerPair (symbol x : Poly d) (symbol y : Poly d) =
      ((p.factorial : ℂ) * (q.factorial : ℂ)) * ∑ s, star (x s) * y s := by
  change fischerPair (∑ s, monomial (occupationExponent d p q s).val (symbolWeight s * x s))
    (symbol y : Poly d) = _
  rw [fischerPair_sum_left, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [fischerPair_monomial, coeff_symbol, star_mul, star_symbolWeight]
  calc
    _ = (symbolWeight s ^ 2 * exponentFactorial (occupationExponent d p q s).val) *
        (star (x s) * y s) := by ring
    _ = _ := by rw [symbolWeight_sq_mul_exponentFactorial]

abbrev PhysicalSpace (d n : ℕ) := EuclideanSpace ℂ (ReflectionEntropy.OccupationPair d n)

/-- The physical coherent symbol, with the row occupation in the conjugate register. -/
noncomputable def physicalPolynomial (d n : ℕ) : PhysicalSpace d n ≃ₗ[ℂ] Bidegree d n n :=
  (WithLp.linearEquiv 2 ℂ _).trans
    ((LinearEquiv.funCongrLeft ℂ ℂ (Equiv.prodComm (Sym (Fin d) n) (Sym (Fin d) n))).trans
      (occupationSymbol d n n))

theorem physicalPolynomial_apply (x : PhysicalSpace d n) :
    physicalPolynomial d n x = ReflectionEntropy.physicalSymbol x.ofLp := rfl

theorem fischerPair_physicalPolynomial (x y : PhysicalSpace d n) :
    fischerPair (physicalPolynomial d n x : Poly d) (physicalPolynomial d n y : Poly d) =
      ((n.factorial : ℂ) * (n.factorial : ℂ)) * ⟪x, y⟫_ℂ := by
  rw [physicalPolynomial_apply, physicalPolynomial_apply, ReflectionEntropy.physicalSymbol,
    ReflectionEntropy.physicalSymbol, fischerPair_symbol, EuclideanSpace.inner_eq_star_dotProduct]
  congr 1
  rw [dotProduct_comm]
  exact Equiv.sum_comp (Equiv.prodComm (Sym (Fin d) n) (Sym (Fin d) n))
    (fun s => star (x.ofLp s) * y.ofLp s)

noncomputable def physicalRadius (d n : ℕ) : PhysicalSpace d n →ₗ[ℂ] PhysicalSpace d (n + 1) :=
  (physicalPolynomial d (n + 1)).symm.toLinearMap.comp <|
    ((Algebra.lmul ℂ (Poly d) (radius d)).restrict
      (fun f hf => by
        change radius d * f ∈ Bidegree d (n + 1) (n + 1)
        simpa only [pow_one, add_comm] using radius_pow_mul_mem_bidegree hf 1)).comp
      (physicalPolynomial d n).toLinearMap

noncomputable def physicalContract (d n : ℕ) : PhysicalSpace d (n + 1) →ₗ[ℂ] PhysicalSpace d n :=
  (physicalPolynomial d n).symm.toLinearMap.comp <|
    (balancedContract d n).comp (physicalPolynomial d (n + 1)).toLinearMap

/-- In normalized occupation coordinates, contraction is the adjoint of radius
multiplication scaled by the square of the higher degree. -/
theorem physicalRadius_inner (x : PhysicalSpace d n) (y : PhysicalSpace d (n + 1)) :
    ((n + 1 : ℕ) : ℂ) ^ 2 * ⟪physicalRadius d n x, y⟫_ℂ =
      ⟪x, physicalContract d n y⟫_ℂ := by
  have hr : (physicalPolynomial d (n + 1) (physicalRadius d n x) : Poly d) =
      radius d * (physicalPolynomial d n x : Poly d) := by
    change ((physicalPolynomial d (n + 1)) ((physicalPolynomial d (n + 1)).symm _) :
      Poly d) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hΔ : (physicalPolynomial d n (physicalContract d n y) : Poly d) =
      contract d (physicalPolynomial d (n + 1) y : Poly d) := by
    change ((physicalPolynomial d n) ((physicalPolynomial d n).symm _) : Poly d) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have h := fischerPair_radius_left (physicalPolynomial d n x : Poly d)
    (physicalPolynomial d (n + 1) y : Poly d)
  rw [← hr, ← hΔ, fischerPair_physicalPolynomial, fischerPair_physicalPolynomial,
    Nat.factorial_succ, Nat.cast_mul] at h
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_left_cancel₀ (mul_ne_zero hf hf)
  convert h using 1
  ring

noncomputable def physicalRadial (d n : ℕ) : Module.End ℂ (PhysicalSpace d n) :=
  (physicalPolynomial d n).symm.conj (balancedRadialContract d n)

theorem physicalRadial_symbol (x : PhysicalSpace d n) :
    (physicalPolynomial d n (physicalRadial d n x) : Poly d) =
      radialContract d (physicalPolynomial d n x : Poly d) := by
  change ((physicalPolynomial d n)
    ((physicalPolynomial d n).symm (balancedRadialContract d n (physicalPolynomial d n x))) :
      Poly d) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem physicalRadial_isSymmetric (d n : ℕ) : (physicalRadial d n).IsSymmetric := by
  intro x y
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_left_cancel₀ (mul_ne_zero hf hf)
  rw [← fischerPair_physicalPolynomial, ← fischerPair_physicalPolynomial,
    physicalRadial_symbol, physicalRadial_symbol, radialContract_apply, radialContract_apply,
    fischerPair_radius_left, fischerPair_radius_right]

theorem physicalRadial_isSelfAdjoint (d n : ℕ) : IsSelfAdjoint (physicalRadial d n) :=
  (LinearMap.isSymmetric_iff_isSelfAdjoint _).mp (physicalRadial_isSymmetric d n)


end ReflectionHarmonics
