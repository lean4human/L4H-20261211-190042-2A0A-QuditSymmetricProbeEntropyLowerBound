import SectorOrbitMass
import PhysicalZonal
import OccupationReflection
import OccupationMultiplicity

open Matrix
open scoped Kronecker

namespace ReflectionEntropy

open ReflectionMeasure

theorem wordOccupation_count_eq_occupationAt {d n : ℕ} (i : Fin d) (u : Word d n) :
    (wordOccupation u : Multiset (Fin d)).count i = occupationAt i u := by
  let f (j : Fin d) : ℕ := if j = i then 2 else 1
  have hcount := word_product_eq_occupation f u
  have hl : (∏ t : Fin n, f (u t)) = (2 : ℕ) ^ occupationAt i u := by
    unfold f occupationAt
    rw [← Finset.prod_filter, Finset.prod_const]
  have hr : (∏ j : Fin d, f j ^ (wordOccupation u : Multiset (Fin d)).count j) =
      (2 : ℕ) ^ (wordOccupation u : Multiset (Fin d)).count i := by
    have hterm (j : Fin d) :
        f j ^ (wordOccupation u : Multiset (Fin d)).count j =
          (if j = i then (2 : ℕ) ^ (wordOccupation u : Multiset (Fin d)).count j else 1) := by
      by_cases hj : j = i <;> simp [f, hj]
    simp only [hterm, Fintype.prod_ite_eq']
  rw [hl, hr] at hcount
  exact (pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).injective hcount.symm

theorem reference_reflection_diagonal {d : ℕ} (i : Fin d) :
    (reflection (referenceCoordinates i) : SmallMat d) =
      diagonal (fun j => if j = i then (-1 : ℂ) else 1) := by
  have hr : (radiusSquared (referenceCoordinates i) : ℂ) = 1 := by
    rw [← radiusSquared_dot, coordinate_reference]
    simp [dotProduct, Pi.single_apply]
  ext j k
  unfold reflection
  rw [hr, coordinate_reference]
  by_cases h : j = k
  · subst k
    by_cases hji : j = i <;> simp [hji]
    norm_num
  · by_cases hji : j = i
    · subst j
      simp [h, Ne.symm h]
    · simp [h, hji]

private theorem occupationEmbedding_transpose_eq_adjoint (d n : ℕ) :
    (occupationEmbedding d n)ᵀ = (occupationEmbedding d n)ᴴ := by
  ext s u
  simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, occupationEmbedding]
  split <;> simp

private theorem tensor_reflection_mul_occupationEmbedding {d n : ℕ} (i : Fin d) :
    tensorWords n (reflection (referenceCoordinates i)) * occupationEmbedding d n =
      occupationEmbedding d n * diagonal
        (fun s : Sym (Fin d) n => (-1 : ℂ) ^ (s : Multiset (Fin d)).count i) := by
  rw [reference_reflection_diagonal, tensor_reflection_diagonal]
  ext u s
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hu : wordOccupation u = s
  · rw [← wordOccupation_count_eq_occupationAt, hu, mul_comm]
  · have hzero : occupationEmbedding d n u s = 0 := by simp [occupationEmbedding, hu]
    rw [hzero, mul_zero, zero_mul]

theorem compressedAmplitude_reference_zonal {d : ℕ} (n : ℕ) (i : Fin d) :
    compressedAmplitude n (referenceCoordinates i) =
      ((Real.sqrt (ReflectionMeasure.dimension d n : ℝ) : ℂ)⁻¹) •
        zonalVector (n := n) i (fun r => (-1 : ℂ) ^ r) := by
  let E := occupationEmbedding d n
  let T := tensorWords n (reflection (referenceCoordinates i))
  let D : Matrix (Sym (Fin d) n) (Sym (Fin d) n) ℂ :=
    diagonal (fun s => (-1 : ℂ) ^ (s : Multiset (Fin d)).count i)
  let c : ℂ := (Real.sqrt (ReflectionMeasure.dimension d n : ℝ) : ℂ)⁻¹
  have hvec : amplitude (n := n) (referenceCoordinates i) =
      c • vec (T * symmetrizer d n)ᵀ := by
    funext u
    rw [frozen_amplitude_eq]
    change _ / _ = c * (T * symmetrizer d n) u.1 u.2
    rw [div_eq_mul_inv, mul_comm]
  have hSE : symmetrizer d n * E = E := by
    rw [← occupationEmbedding_projection, Matrix.mul_assoc]
    change E * (Eᴴ * E) = E
    rw [occupationEmbedding_isometry, Matrix.mul_one]
  have hTE : T * E = E * D := tensor_reflection_mul_occupationEmbedding i
  have hcompress : Eᴴ * (T * symmetrizer d n) * E = D := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hSE, hTE, ← Matrix.mul_assoc,
      occupationEmbedding_isometry, Matrix.one_mul]
  have htranspose : Eᴴ * (T * symmetrizer d n)ᵀ * (Eᴴ)ᵀ = D := by
    have hE : Eᵀ = Eᴴ := occupationEmbedding_transpose_eq_adjoint d n
    have hD : Dᵀ = D := Matrix.diagonal_transpose _
    have h := congrArg Matrix.transpose hcompress
    simpa only [Matrix.transpose_mul, hE, hD, Matrix.mul_assoc] using h
  unfold compressedAmplitude
  rw [hvec, Matrix.mulVec_smul, pairedEmbedding, Matrix.conjTranspose_kronecker]
  change c • ((Eᴴ ⊗ₖ Eᴴ) *ᵥ vec (T * symmetrizer d n)ᵀ) = c • _
  rw [Matrix.kronecker_mulVec_vec, htranspose]
  congr 1
  funext ⟨s, t⟩
  change (diagonal (fun u : Sym (Fin d) n => (-1 : ℂ) ^ (u : Multiset (Fin d)).count i)) t s =
    if s = t then (-1 : ℂ) ^ (s : Multiset (Fin d)).count i else 0
  by_cases hs : s = t
  · subst t
    rw [Matrix.diagonal_apply_eq, ite_eq_left rfl]
  · rw [Matrix.diagonal_apply_ne _ (Ne.symm hs), ite_eq_right hs]

/-- The frozen compressed reference probe is the normalized diagonal sign vector. -/
theorem compressedProbe_reference_zonal {d : ℕ} (hd : 3 ≤ d) (n : ℕ) (i : Fin d) :
    compressedProbe n (referenceCoordinates i) =
      ((Real.sqrt (candidateDimension (d - 2) n) : ℂ)⁻¹) •
        WithLp.toLp 2 (zonalVector (n := n) i (fun r => (-1 : ℂ) ^ r)) := by
  unfold compressedProbe
  rw [compressedAmplitude_reference_zonal, dimension_eq_candidateDimension hd n, WithLp.toLp_smul]

theorem unnormalizedAxisProbe_eq_zonal {d : ℕ} (n : ℕ) (i : Fin d) :
    unnormalizedAxisProbe n i = WithLp.toLp 2 (zonalVector (n := n) i (fun r => (-1 : ℂ) ^ r)) := by
  have hd : 0 < d := i.isLt.pos
  have hdim : 0 < (ReflectionMeasure.dimension d n : ℝ) := by
    unfold ReflectionMeasure.dimension
    exact_mod_cast Nat.choose_pos (by omega : d - 1 ≤ n + d - 1)
  have hnorm : (Real.sqrt (ReflectionMeasure.dimension d n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hdim).ne'
  unfold unnormalizedAxisProbe compressedProbe
  rw [compressedAmplitude_reference_zonal, WithLp.toLp_smul, smul_smul, mul_inv_cancel₀ hnorm,
    one_smul]


end ReflectionEntropy
