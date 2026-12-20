import PhysicalSymbol
import CyclicSphereKernel

open Matrix
open scoped BigOperators InnerProductSpace

namespace ReflectionEntropy

noncomputable def matrixUnitaryIsometry {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) (hA : Aᴴ*A = 1) (hB : A*B = 1) (hB' : B*A = 1) :
    EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ I := by
  let L := A.toEuclideanLin
  let K := B.toEuclideanLin
  have hi₁ : L.comp K = LinearMap.id := by
    rw [← Matrix.toLpLin_mul_same, hB, Matrix.toLpLin_one]
  have hi₂ : K.comp L = LinearMap.id := by
    rw [← Matrix.toLpLin_mul_same, hB', Matrix.toLpLin_one]
  let E : EuclideanSpace ℂ I ≃ₗ[ℂ] EuclideanSpace ℂ I :=
    { L with
      invFun := K
      left_inv := fun x => congrFun (congrArg DFunLike.coe hi₂) x
      right_inv := fun x => congrFun (congrArg DFunLike.coe hi₁) x }
  have hadj : L.adjoint.comp L = LinearMap.id := by
    change A.toEuclideanLin.adjoint.comp A.toEuclideanLin = _
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← Matrix.toLpLin_mul_same,
      hA, Matrix.toLpLin_one]
  refine { E with norm_map' := ?_ }
  intro x
  have h := (L.toContinuousLinearMap.norm_map_iff_adjoint_comp_self).2
  apply h
  apply ContinuousLinearMap.ext
  intro y
  change (L.adjoint.comp L) y = y
  rw [hadj]
  rfl

noncomputable def compressedIsometry (d n : ℕ)
    (U : unitary (ReflectionMeasure.SmallMat d)) :
    EuclideanSpace ℂ (OccupationPair d n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (OccupationPair d n) :=
  matrixUnitaryIsometry (compressedRepresentation d n U) (compressedRepresentation d n U⁻¹)
    (compressedRepresentation_adjoint_mul U)
    (by rw [← map_mul, mul_inv_cancel, map_one])
    (by rw [← map_mul, inv_mul_cancel, map_one])

theorem compressedIsometry_apply {d n : ℕ}
    (U : unitary (ReflectionMeasure.SmallMat d)) (x : OccupationPair d n → ℂ) :
    compressedIsometry d n U (WithLp.toLp 2 x) =
      WithLp.toLp 2 (compressedRepresentation d n U *ᵥ x) := by
  change (compressedRepresentation d n U).toEuclideanLin (WithLp.toLp 2 x) = _
  rw [Matrix.toLpLin_apply]

theorem coherentPairStandard_span (d n : ℕ) (hd : 0 < d) :
    Submodule.span ℂ (Set.range (fun v : ReflectionHarmonics.UnitSphere d =>
      WithLp.toLp 2 (coherentPairStandard n v.val))) = ⊤ := by
  apply span_range_eq_top_of_inner_separates
  intro x hx
  have he : physicalSymbol x.ofLp = 0 := by
    apply (ReflectionHarmonics.evaluateAt_sphere_injective (p:=n) (q:=n) hd)
    funext v
    change ReflectionHarmonics.evaluateAt v.val (physicalSymbol x.ofLp : ReflectionHarmonics.Poly d) = ReflectionHarmonics.evaluateAt v.val (0 : ReflectionHarmonics.Poly d)
    rw [physicalSymbol_eval]
    have h := hx v
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    rw [h]
    rfl
  have hf := (ReflectionHarmonics.occupationSymbol d n n).injective
    (show ReflectionHarmonics.occupationSymbol d n n (fun s => x.ofLp s.swap) =
      ReflectionHarmonics.occupationSymbol d n n 0 by
        rw [map_zero]; exact he)
  ext s
  have h := congrFun hf s.swap
  simpa using h


end ReflectionEntropy
