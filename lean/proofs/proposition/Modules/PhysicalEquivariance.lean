import CompressedHilbert
import ContractionCovariance

open Matrix
open scoped InnerProductSpace

namespace ReflectionEntropy

noncomputable def unitaryOfIsometry {I : Type*} [Fintype I] [DecidableEq I]
    (U : EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ I) :
    unitary (Matrix I I ℂ) := by
  let A := Matrix.toEuclideanLin.symm U.toLinearEquiv.toLinearMap
  have hA : A.toEuclideanLin = U.toLinearEquiv.toLinearMap :=
    Matrix.toEuclideanLin.apply_symm_apply _
  have h1 : Aᴴ * A = 1 := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hA, Matrix.toLpLin_one, U.adjoint_toLinearMap_eq_symm]
    apply LinearMap.ext
    intro x
    exact U.symm_apply_apply x
  exact ⟨A, ⟨h1, mul_eq_one_comm.mp h1⟩⟩

theorem unitaryOfIsometry_mulVec {I : Type*} [Fintype I] [DecidableEq I]
    (U : EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ I) (v : I → ℂ) :
    ((unitaryOfIsometry U : Matrix I I ℂ) *ᵥ v) = (U (WithLp.toLp 2 v)).ofLp := by
  let A := Matrix.toEuclideanLin.symm U.toLinearEquiv.toLinearMap
  change A *ᵥ v = _
  have h := Matrix.toEuclideanLin.apply_symm_apply U.toLinearEquiv.toLinearMap
  have hh := congrArg (fun L : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ I =>
    (L (WithLp.toLp 2 v)).ofLp) h
  exact hh

theorem physicalSymbol_covariance {d n : ℕ}
    (U : unitary (ReflectionMeasure.SmallMat d)) (x : OccupationPair d n → ℂ) :
    physicalSymbol (compressedRepresentation d n U *ᵥ x) =
      ReflectionHarmonics.bidegreeRepresentation d n n U (physicalSymbol x) := by
  apply Subtype.ext
  apply ReflectionHarmonics.evaluateAt_injective d
  funext v
  change ReflectionHarmonics.evaluateAt v (physicalSymbol (compressedRepresentation d n U *ᵥ x) : ReflectionHarmonics.Poly d) = ReflectionHarmonics.evaluateAt v ((ReflectionHarmonics.bidegreeRepresentation d n n U (physicalSymbol x)) : ReflectionHarmonics.Poly d)
  rw [physicalSymbol_eval_covariance]
  change _ = ReflectionHarmonics.evaluateAt v
    (ReflectionHarmonics.polyPullback (U : ReflectionMeasure.SmallMat d)ᴴ
      (physicalSymbol x : ReflectionHarmonics.Poly d))
  rw [ReflectionHarmonics.evaluateAt_polyPullback]
  rfl

noncomputable def physicalSymbolLinear (d n : ℕ) :
    EuclideanSpace ℂ (OccupationPair d n) ≃ₗ[ℂ] ReflectionHarmonics.Bidegree d n n :=
  (WithLp.linearEquiv 2 ℂ _).trans <|
    (LinearEquiv.funCongrLeft ℂ ℂ (Equiv.prodComm (Sym (Fin d) n) (Sym (Fin d) n))).trans
      (ReflectionHarmonics.occupationSymbol d n n)

theorem physicalSymbolLinear_apply {d n : ℕ} (x : EuclideanSpace ℂ (OccupationPair d n)) :
    physicalSymbolLinear d n x = physicalSymbol x.ofLp := rfl


end ReflectionEntropy
