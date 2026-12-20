import CoherentPair

open Matrix
open scoped BigOperators Kronecker

namespace ReflectionEntropy

theorem compressedRepresentation_adjoint_mul {d n : ℕ}
    (U : unitary (ReflectionMeasure.SmallMat d)) :
    (compressedRepresentation d n U)ᴴ * compressedRepresentation d n U = 1 := by
  let E := pairedEmbedding d n
  let T := ReflectionMeasure.probeRepresentation d n U
  have hT : Tᴴ * T = 1 :=
    ReflectionMeasure.probeAction_adjoint_mul n _ (Unitary.star_mul_self_of_mem U.property)
  have hP := (pairedProjection_commute_action n (U : ReflectionMeasure.SmallMat d)).eq
  change (symmetrizer d n ⊗ₖ symmetrizer d n) * T =
    T * (symmetrizer d n ⊗ₖ symmetrizer d n) at hP
  change (Eᴴ*T*E)ᴴ * (Eᴴ*T*E) = 1
  have hEE : E * (Eᴴ * (T * E)) = T * E := by
    rw [← Matrix.mul_assoc, pairedEmbedding_projection, ← Matrix.mul_assoc, hP,
      Matrix.mul_assoc, ← pairedEmbedding_projection, Matrix.mul_assoc, pairedEmbedding_isometry,
      Matrix.mul_one]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hEE]
  rw [← Matrix.mul_assoc Tᴴ T, hT, Matrix.one_mul, pairedEmbedding_isometry]

theorem compressedRepresentation_inv_eq_adjoint {d n : ℕ}
    (U : unitary (ReflectionMeasure.SmallMat d)) :
    compressedRepresentation d n U⁻¹ = (compressedRepresentation d n U)ᴴ := by
  have h := compressedRepresentation_adjoint_mul (n:=n) U
  have hh : compressedRepresentation d n U * compressedRepresentation d n U⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  calc
    _ = ((compressedRepresentation d n U)ᴴ * compressedRepresentation d n U) *
      compressedRepresentation d n U⁻¹ := by rw [h, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, hh, Matrix.mul_one]

noncomputable def physicalSymbol {d n : ℕ} (x : OccupationPair d n → ℂ) :
    ReflectionHarmonics.Bidegree d n n :=
  ReflectionHarmonics.symbol (fun s => x s.swap)

theorem physicalSymbol_eval {d n : ℕ} (x : OccupationPair d n → ℂ) (v : Fin d → ℂ) :
    ReflectionHarmonics.evaluateAt v (physicalSymbol x : ReflectionHarmonics.Poly d) =
      (star (coherentPairStandard n v)) ⬝ᵥ x := by
  rw [physicalSymbol, symbol_eq_coherent_pair]
  change (∑ s : OccupationPair d n, star (coherentPair n v s) * x s.swap) = _
  rw [← Equiv.sum_comp (Equiv.prodComm (Sym (Fin d) n) _) (fun s =>
    star (coherentPair n v s) * x s.swap)]
  rfl

theorem physicalSymbol_eval_covariance {d n : ℕ}
    (U : unitary (ReflectionMeasure.SmallMat d)) (x : OccupationPair d n → ℂ)
    (v : Fin d → ℂ) :
    ReflectionHarmonics.evaluateAt v
        (physicalSymbol (compressedRepresentation d n U *ᵥ x) : ReflectionHarmonics.Poly d) =
      ReflectionHarmonics.evaluateAt ((↑U⁻¹ : ReflectionMeasure.SmallMat d) *ᵥ v)
        (physicalSymbol x : ReflectionHarmonics.Poly d) := by
  rw [physicalSymbol_eval, physicalSymbol_eval, ← coherentPairStandard_covariance U⁻¹ v,
    compressedRepresentation_inv_eq_adjoint]
  let A := compressedRepresentation d n U
  let w := coherentPairStandard n v
  change star w ⬝ᵥ (A *ᵥ x) = star (Aᴴ *ᵥ w) ⬝ᵥ x
  rw [dotProduct_mulVec]
  congr 1
  funext j
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply, Matrix.conjTranspose_apply,
    mul_comm]
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_mul, star_star, mul_comm]


end ReflectionEntropy
