import OccupationBasis
import ProbeNormalization

open Matrix MeasureTheory
open scoped BigOperators Kronecker

namespace ReflectionEntropy

abbrev OccupationPair (d n : ℕ) := Sym (Fin d) n × Sym (Fin d) n

noncomputable def pairedEmbedding (d n : ℕ) :
    Matrix (ReflectionMeasure.ProbeIndex d n) (OccupationPair d n) ℂ :=
  occupationEmbedding d n ⊗ₖ occupationEmbedding d n

theorem pairedEmbedding_isometry (d n : ℕ) :
    (pairedEmbedding d n)ᴴ * pairedEmbedding d n = 1 := by
  rw [pairedEmbedding, conjTranspose_kronecker, ← mul_kronecker_mul,
    occupationEmbedding_isometry, one_kronecker_one]

theorem pairedEmbedding_projection (d n : ℕ) :
    pairedEmbedding d n * (pairedEmbedding d n)ᴴ = symmetrizer d n ⊗ₖ symmetrizer d n := by
  rw [pairedEmbedding, conjTranspose_kronecker, ← mul_kronecker_mul,
    occupationEmbedding_projection]

theorem symmetrizer_transpose (d n : ℕ) : (symmetrizer d n)ᵀ = symmetrizer d n := by
  ext u v
  simp only [Matrix.transpose_apply, symmetrizer_apply_occupation]
  by_cases h : wordOccupation u = wordOccupation v
  · simp [h]
  · simp [h, Ne.symm h]

theorem pairedProjection_amplitude {d n : ℕ} (x : ReflectionMeasure.Coordinates d) :
    (symmetrizer d n ⊗ₖ symmetrizer d n) *ᵥ (ReflectionMeasure.amplitude (n:=n) x) =
      ReflectionMeasure.amplitude x := by
  let S := symmetrizer d n
  let B := tensorWords n (ReflectionMeasure.reflection x) * S
  let c : ℂ := (Real.sqrt (ReflectionMeasure.dimension d n : ℝ) : ℂ)⁻¹
  have hvec : ReflectionMeasure.amplitude (n:=n) x = vec (c • Bᵀ) := by
    funext u
    simp only [frozen_amplitude_eq, Matrix.vec, Matrix.smul_apply, Matrix.transpose_apply,
      smul_eq_mul, B, S, c, div_eq_mul_inv, mul_comm]
  rw [hvec, kronecker_mulVec_vec]
  congr 1
  change S * (c • Bᵀ) * Sᵀ = c • Bᵀ
  rw [show Sᵀ = S from symmetrizer_transpose d n]
  have hb : S * B * S = B := by
    let R : Matrix (Fin d) (Fin d) ℂ := ReflectionMeasure.reflection x
    change symmetrizer d n * (tensorWords n R * symmetrizer d n) * symmetrizer d n =
      tensorWords n R * symmetrizer d n
    rw [← Matrix.mul_assoc, symmetrizer_commutes_tensor, Matrix.mul_assoc,
      symmetrizer_idempotent, Matrix.mul_assoc, symmetrizer_idempotent]
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  have hh := congrArg Matrix.transpose hb
  simpa only [Matrix.transpose_mul, show Sᵀ = S from symmetrizer_transpose d n, Matrix.mul_assoc] using hh

theorem pairedProjection_density (d n : ℕ) (hd : 0 < d) :
    (symmetrizer d n ⊗ₖ symmetrizer d n) * ReflectionMeasure.density d n =
      ReflectionMeasure.density d n := by
  let I := ReflectionMeasure.ProbeIndex d n
  let S : Matrix I I ℂ := symmetrizer d n ⊗ₖ symmetrizer d n
  let ψ := ReflectionMeasure.amplitude (d:=d) (n:=n)
  let μ := ReflectionMeasure.ballProbability d
  have : Nonempty (Fin d × Fin 2) := ⟨⟨⟨0,hd⟩,0⟩⟩
  have hnorm : ∀ᵐ x ∂μ, ∑ i, Complex.normSq (ψ x i) = 1 := by
    filter_upwards [ReflectionMeasure.ballProbability_ae_ne_zero d] with x hx
    exact frozen_amplitude_unit hd hx
  have hint := ReflectionMeasure.covariance_integrable_of_unit μ ψ
    ReflectionMeasure.amplitude_measurable hnorm
  rw [ReflectionMeasure.density_eq_covariance]
  ext i j
  change (∑ a : I, S i a * (∫ x, ψ x a * star (ψ x j) ∂μ)) =
    ∫ x, ψ x i * star (ψ x j) ∂μ
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun a _ => (hint a j).const_mul _)]
  apply integral_congr_ae
  filter_upwards [] with x
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  change (S *ᵥ ψ x) i * star (ψ x j) = _
  rw [pairedProjection_amplitude x]

noncomputable def compressedDensity (d n : ℕ) : Matrix (OccupationPair d n) (OccupationPair d n) ℂ :=
  (pairedEmbedding d n)ᴴ * ReflectionMeasure.density d n * pairedEmbedding d n

theorem compressedDensity_charpoly (d n : ℕ) (hd : 0 < d) :
    (ReflectionMeasure.density d n).charpoly =
      Polynomial.X ^ (Fintype.card (ReflectionMeasure.ProbeIndex d n) -
        Fintype.card (OccupationPair d n)) * (compressedDensity d n).charpoly := by
  let E := pairedEmbedding d n
  let D := ReflectionMeasure.density d n
  have hcard : Fintype.card (OccupationPair d n) ≤
      Fintype.card (ReflectionMeasure.ProbeIndex d n) := by
    apply Fintype.card_le_of_surjective (fun uv : ReflectionMeasure.ProbeIndex d n =>
      (wordOccupation uv.1, wordOccupation uv.2))
    exact wordOccupation_surjective.prodMap wordOccupation_surjective
  have he : E * (Eᴴ * D) = D := by
    rw [← Matrix.mul_assoc, pairedEmbedding_projection, pairedProjection_density d n hd]
  simpa only [he, compressedDensity, E, D] using Matrix.charpoly_mul_comm_of_le E (Eᴴ * D) hcard


end ReflectionEntropy
