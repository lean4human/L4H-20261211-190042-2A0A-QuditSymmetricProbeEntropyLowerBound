import PhysicalEquivariance
import ZonalFixedLine
import CyclicIrreducible

open Matrix ReflectionHarmonics
open scoped InnerProductSpace

namespace ReflectionEntropy

abbrev CompressedSpace (d n : ℕ) := EuclideanSpace ℂ (OccupationPair d n)

noncomputable def physicalSphereMap (d n : ℕ) : CompressedSpace d n →ₗ[ℂ] (UnitSphere d → ℂ) :=
  (sphereRestriction d n n).comp (physicalSymbolLinear d n).toLinearMap

theorem physicalSphereMap_injective (d n : ℕ) (hd : 0 < d) : Function.Injective (physicalSphereMap d n) :=
  (evaluateAt_sphere_injective hd).comp (physicalSymbolLinear d n).injective

theorem physicalSphereMap_eval {d n : ℕ} (x : CompressedSpace d n) (v : UnitSphere d) :
    physicalSphereMap d n x v = evaluateAt v.val (physicalSymbol x.ofLp : Poly d) := rfl

def coordinateStabilizer {d : ℕ} (i : Fin d) : Set (unitary (ReflectionMeasure.SmallMat d)) :=
  {U | (U : ReflectionMeasure.SmallMat d) *ᵥ (euclideanCoordinate i).ofLp = (euclideanCoordinate i).ofLp}

noncomputable def referenceCoherent (n : ℕ) {d : ℕ} (i : Fin d) : CompressedSpace d n :=
  WithLp.toLp 2 (coherentPairStandard n (euclideanCoordinate i).ofLp)

theorem compressedIsometry_coherent {d n : ℕ} (U : unitary (ReflectionMeasure.SmallMat d)) (v : Fin d → ℂ) :
    compressedIsometry d n U (WithLp.toLp 2 (coherentPairStandard n v)) =
      WithLp.toLp 2 (coherentPairStandard n ((U : ReflectionMeasure.SmallMat d) *ᵥ v)) := by
  rw [compressedIsometry_apply, coherentPairStandard_covariance]

theorem referenceCoherent_fixed {d n : ℕ} (i : Fin d) {U : unitary (ReflectionMeasure.SmallMat d)}
    (hU : U ∈ coordinateStabilizer i) :
    compressedIsometry d n U (referenceCoherent n i) = referenceCoherent n i := by
  unfold referenceCoherent
  rw [compressedIsometry_coherent]
  change (U : ReflectionMeasure.SmallMat d) *ᵥ (euclideanCoordinate i).ofLp =
    (euclideanCoordinate i).ofLp at hU
  rw [hU]

/-- The reference coherent vector is cyclic in the entire compressed space. -/
theorem referenceCoherent_cyclic {d n : ℕ} (i : Fin d) :
    Submodule.span ℂ (Set.range (fun U : unitary (ReflectionMeasure.SmallMat d) =>
      compressedIsometry d n U (referenceCoherent n i))) = ⊤ := by
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  rw [← coherentPairStandard_span d n hd]
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro _ ⟨U,rfl⟩
    change compressedIsometry d n U (referenceCoherent n i) ∈ _
    unfold referenceCoherent
    rw [compressedIsometry_coherent]
    apply Submodule.subset_span
    have hUnit : ∑ l, Complex.normSq (((U : ReflectionMeasure.SmallMat d) *ᵥ (euclideanCoordinate i).ofLp) l) = 1 := by
      rw [normSq_mulVec_eq _ (Unitary.star_mul_self_of_mem U.property)]
      exact (norm_one_iff_unitSphere _).1 (euclideanCoordinate_norm i)
    exact ⟨⟨_, hUnit⟩, rfl⟩
  · apply Submodule.span_le.2
    rintro _ ⟨v,rfl⟩
    let y : ComplexWords d := WithLp.toLp 2 v.val
    have hy : ‖y‖=1 := (norm_one_iff_unitSphere y).2 v.property
    obtain ⟨T,hT⟩ := exists_isometry_of_gram_eq (v := fun _ : Unit => euclideanCoordinate i)
      (w := fun _ : Unit => y) (by
        intro x z
        simp [inner_self_eq_norm_sq_to_K, euclideanCoordinate_norm, hy])
    let U := unitaryOfIsometry T
    have hU : (U : ReflectionMeasure.SmallMat d) *ᵥ (euclideanCoordinate i).ofLp = v.val := by
      unfold U
      rw [unitaryOfIsometry_mulVec]
      change (T (euclideanCoordinate i)).ofLp = _
      rw [hT ()]
    apply Submodule.subset_span
    refine ⟨U, ?_⟩
    change compressedIsometry d n U (referenceCoherent n i) = WithLp.toLp 2 (coherentPairStandard n v.val)
    rw [referenceCoherent, compressedIsometry_coherent, hU]

/-- Fixed vectors for the physical stabilizer give fixed sphere functions under the geometric
coordinate action. -/
theorem physicalSphereMap_fixed {d n : ℕ} (i : Fin d) (x : CompressedSpace d n)
    (h : ∀ U ∈ coordinateStabilizer i, compressedIsometry d n U x = x) :
    SphereRayInvariant i (physicalSphereMap d n x) := by
  intro T hT v
  let U := unitaryOfIsometry T
  have hU : U ∈ coordinateStabilizer i := by
    change ((unitaryOfIsometry T : ReflectionMeasure.SmallMat d) *ᵥ (euclideanCoordinate i).ofLp) = _
    rw [unitaryOfIsometry_mulVec]
    change (T (euclideanCoordinate i)).ofLp = _
    rw [hT]
  have hUi : U⁻¹ ∈ coordinateStabilizer i := by
    have he : (U : ReflectionMeasure.SmallMat d) *ᵥ (euclideanCoordinate i).ofLp = (euclideanCoordinate i).ofLp := hU
    change (↑U⁻¹ : ReflectionMeasure.SmallMat d) *ᵥ (euclideanCoordinate i).ofLp = _
    calc
      _ = (↑U⁻¹ : ReflectionMeasure.SmallMat d) *ᵥ ((U : ReflectionMeasure.SmallMat d) *ᵥ (euclideanCoordinate i).ofLp) := by rw [he]
      _ = _ := by
        rw [Matrix.mulVec_mulVec]
        have hmul : (↑U⁻¹ : ReflectionMeasure.SmallMat d) * (↑U : ReflectionMeasure.SmallMat d) = 1 := by
          exact congrArg Subtype.val (inv_mul_cancel U)
        rw [hmul, Matrix.one_mulVec]
  have hs := congrArg WithLp.ofLp (h U⁻¹ hUi)
  have hs' : compressedRepresentation d n U⁻¹ *ᵥ x.ofLp = x.ofLp := by
    have ht := compressedIsometry_apply (n := n) U⁻¹ x.ofLp
    rw [WithLp.toLp_ofLp] at ht
    rw [ht] at hs
    exact hs
  have he := physicalSymbol_eval_covariance U⁻¹ x.ofLp v.val
  rw [hs', inv_inv] at he
  rw [unitaryOfIsometry_mulVec T] at he
  exact he.symm

end ReflectionEntropy
