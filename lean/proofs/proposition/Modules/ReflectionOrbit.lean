import CompressedHilbert

open Matrix MeasureTheory
open scoped InnerProductSpace Kronecker

namespace ReflectionEntropy

open ReflectionMeasure

theorem exists_unitary_column {d : ℕ} (i : Fin d) (v : Fin d → ℂ)
    (hv : ∑ j, Complex.normSq (v j) = 1) :
    ∃ U : unitary (SmallMat d), (U : SmallMat d) *ᵥ Pi.single i 1 = v := by
  classical
  let e : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 v
  have he : ‖e‖ = 1 := by
    have hs : ‖e‖ ^ 2 = 1 := by
      simpa [e, PiLp.norm_sq_eq_of_L2, Complex.sq_norm] using hv
    nlinarith [norm_nonneg e]
  have hon : Orthonormal ℂ (({i} : Set (Fin d)).domRestrict (fun _ => e)) :=
    orthonormal_subsingleton_iff.mpr (fun _ => he)
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) = Fintype.card (Fin d) :=
    Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin d) ℂ).toBasis
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq hdim
  let U : SmallMat d := fun j k => (b k).ofLp j
  have hU : Uᴴ * U = 1 := by
    ext j k
    rw [← inner_matrix_col_col U U]
    change ⟪b j, b k⟫_ℂ = (1 : SmallMat d) j k
    rw [orthonormal_iff_ite.mp b.orthonormal, Matrix.one_apply]
  refine ⟨⟨U, Unitary.mem_iff.mpr ⟨hU, mul_eq_one_comm.mp hU⟩⟩, ?_⟩
  funext j
  change (U *ᵥ Pi.single i 1) j = v j
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, U, hb i (Set.mem_singleton i), e]

/-- Real coordinates of the standard basis vector (e_i). -/
def referenceCoordinates {d : ℕ} (i : Fin d) : Coordinates d := Pi.single (i, 0) 1

theorem coordinate_reference {d : ℕ} (i : Fin d) :
    coordinate (referenceCoordinates i) = Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst j
    apply Complex.ext <;> simp [coordinate, referenceCoordinates]
  · apply Complex.ext <;> simp [coordinate, referenceCoordinates, h]

noncomputable def compressedAmplitude {d : ℕ} (n : ℕ) (x : Coordinates d) :
    OccupationPair d n → ℂ :=
  (pairedEmbedding d n)ᴴ *ᵥ amplitude x

theorem compressedAmplitude_transport {d n : ℕ} (U : unitary (SmallMat d))
    (x : Coordinates d) :
    compressedAmplitude n
      (coordinateTransport (U : SmallMat d) (Unitary.star_mul_self_of_mem U.property)
        (Unitary.mul_star_self_of_mem U.property) x) =
      compressedRepresentation d n U *ᵥ compressedAmplitude n x := by
  let E := pairedEmbedding d n
  let T := probeRepresentation d n U
  have hp : E *ᵥ (Eᴴ *ᵥ amplitude (n := n) x) = amplitude x := by
    rw [mulVec_mulVec, pairedEmbedding_projection, pairedProjection_amplitude]
  unfold compressedAmplitude
  rw [amplitude_transport (U : SmallMat d) (Unitary.star_mul_self_of_mem U.property)
    (Unitary.mul_star_self_of_mem U.property)]
  change Eᴴ *ᵥ (T *ᵥ amplitude x) =
    (Eᴴ * T * E) *ᵥ (Eᴴ *ᵥ amplitude x)
  rw [← mulVec_mulVec, ← mulVec_mulVec, hp]

theorem compressedAmplitude_smul {d n : ℕ} (r : ℝ) (hr : r ≠ 0) (x : Coordinates d) :
    compressedAmplitude n (r • x) = compressedAmplitude n x := by
  unfold compressedAmplitude
  rw [show amplitude (n := n) (r • x) = amplitude x from
    funext (amplitude_smul r hr x)]

/-- Every nonzero coordinate gives the normalized reference probe up to the physical action. -/
theorem compressedAmplitude_in_orbit {d n : ℕ} (i : Fin d) {x : Coordinates d} (hx : x ≠ 0) :
    ∃ U : unitary (SmallMat d),
      compressedAmplitude n x = compressedRepresentation d n U *ᵥ
        compressedAmplitude n (referenceCoordinates i) := by
  let r : ℝ := ‖(WithLp.toLp 2 x : Euc d)‖
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr (by simpa using hx)
  let y := r⁻¹ • x
  have hy : radiusSquared y = 1 := by
    rw [radiusSquared_smul, ← norm_sq_eq_radius]
    change r⁻¹ ^ 2 * r ^ 2 = 1
    rw [← mul_pow, inv_mul_cancel₀ hr, one_pow]
  have hnorm : ∑ j, Complex.normSq (coordinate y j) = 1 := by
    rw [← hy]
    exact Finset.sum_congr rfl (fun j _ => (Complex.sq_norm _).symm.trans (norm_coordinate_sq y j))
  obtain ⟨U, hU⟩ := exists_unitary_column i (coordinate y) hnorm
  let A := coordinateTransport (U : SmallMat d) (Unitary.star_mul_self_of_mem U.property)
    (Unitary.mul_star_self_of_mem U.property)
  have hAy : A (referenceCoordinates i) = y := by
    apply (coordinateEquiv d).injective
    change coordinate (A (referenceCoordinates i)) = coordinate y
    rw [coordinate_transport, coordinate_reference, hU]
  refine ⟨U, ?_⟩
  rw [← compressedAmplitude_transport]
  change compressedAmplitude n x = compressedAmplitude n (A (referenceCoordinates i))
  rw [hAy, compressedAmplitude_smul r⁻¹ (inv_ne_zero hr)]


end ReflectionEntropy
