import CompressedDensity
import UnitaryCovariance

open Matrix
open scoped BigOperators Kronecker

namespace ReflectionEntropy

theorem pairedProjection_commute_action {d : ℕ} (n : ℕ) (U : ReflectionMeasure.SmallMat d) :
    Commute (symmetrizer d n ⊗ₖ symmetrizer d n) (ReflectionMeasure.probeAction n U) := by
  let S := symmetrizer d n
  let T := tensorWords n U
  have hST : S * T = T * S := symmetrizer_commutes_tensor U
  have hSreal : S.map (starRingEnd ℂ) = S := by
    ext u v
    by_cases h : wordOccupation u = wordOccupation v <;> simp [S, symmetrizer_apply_occupation, h]
  have hSTbar : S * T.map (starRingEnd ℂ) = T.map (starRingEnd ℂ) * S := by
    have hh := congrArg (fun M : Matrix (Word d n) (Word d n) ℂ => M.map (starRingEnd ℂ)) hST
    simpa only [Matrix.map_mul, hSreal] using hh
  change (S ⊗ₖ S) * (T ⊗ₖ T.map (starRingEnd ℂ)) =
    (T ⊗ₖ T.map (starRingEnd ℂ)) * (S ⊗ₖ S)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hST, hSTbar]

noncomputable def compressedRepresentation (d n : ℕ) :
    unitary (ReflectionMeasure.SmallMat d) →* Matrix (OccupationPair d n) (OccupationPair d n) ℂ where
  toFun U := (pairedEmbedding d n)ᴴ * ReflectionMeasure.probeRepresentation d n U * pairedEmbedding d n
  map_one' := by rw [map_one, Matrix.mul_one, pairedEmbedding_isometry]
  map_mul' U V := by
    let E := pairedEmbedding d n
    let T := ReflectionMeasure.probeRepresentation d n U
    let S := ReflectionMeasure.probeRepresentation d n V
    have hP := (pairedProjection_commute_action n (V : ReflectionMeasure.SmallMat d)).eq
    change (symmetrizer d n ⊗ₖ symmetrizer d n) * S = S * (symmetrizer d n ⊗ₖ symmetrizer d n) at hP
    have hi : E * (Eᴴ * (S * E)) = S * E := by
      rw [← Matrix.mul_assoc, pairedEmbedding_projection, ← Matrix.mul_assoc, hP,
        Matrix.mul_assoc, ← pairedEmbedding_projection, Matrix.mul_assoc, pairedEmbedding_isometry,
        Matrix.mul_one]
    simp only [map_mul]
    change Eᴴ * (T * S) * E = (Eᴴ * T * E) * (Eᴴ * S * E)
    simp only [Matrix.mul_assoc, hi]

theorem compressedDensity_commute {d : ℕ} (n : ℕ) (hd : 0 < d)
    (U : unitary (ReflectionMeasure.SmallMat d)) :
    Commute (compressedDensity d n) (compressedRepresentation d n U) := by
  let E := pairedEmbedding d n
  let D := ReflectionMeasure.density d n
  let S := ReflectionMeasure.probeRepresentation d n U
  have hP := (pairedProjection_commute_action n (U : ReflectionMeasure.SmallMat d)).eq
  change (symmetrizer d n ⊗ₖ symmetrizer d n) * S = S * (symmetrizer d n ⊗ₖ symmetrizer d n) at hP
  have hSE : E * (Eᴴ * (S * E)) = S * E := by
    rw [← Matrix.mul_assoc, pairedEmbedding_projection, ← Matrix.mul_assoc, hP,
      Matrix.mul_assoc, ← pairedEmbedding_projection, Matrix.mul_assoc, pairedEmbedding_isometry,
      Matrix.mul_one]
  have hDE : E * (Eᴴ * (D * E)) = D * E := by
    rw [← Matrix.mul_assoc, pairedEmbedding_projection, ← Matrix.mul_assoc,
      pairedProjection_density d n hd]
  change (Eᴴ * D * E) * (Eᴴ * S * E) = (Eᴴ * S * E) * (Eᴴ * D * E)
  simp only [Matrix.mul_assoc, hSE, hDE]
  have hDS : D * S = S * D := (ReflectionMeasure.density_commute_unitary n hd U).eq
  rw [← Matrix.mul_assoc D S, hDS,
    Matrix.mul_assoc]


end ReflectionEntropy
