import PhysicalFixedLine

open Matrix ReflectionHarmonics
open scoped InnerProductSpace

namespace ReflectionEntropy

variable {d n : ℕ}

noncomputable def layerIsometry (W : Submodule ℂ (CompressedSpace d n))
    (hW : ∀ U : unitary (ReflectionMeasure.SmallMat d),
      W.map (compressedIsometry d n U).toLinearEquiv.toLinearMap = W)
    (U : unitary (ReflectionMeasure.SmallMat d)) : W ≃ₗᵢ[ℂ] W :=
  ((compressedIsometry d n U).submoduleMap W).trans
    (LinearIsometryEquiv.ofEq _ _ (hW U))

@[simp] theorem layerIsometry_coe (W : Submodule ℂ (CompressedSpace d n))
    (hW : ∀ U : unitary (ReflectionMeasure.SmallMat d),
      W.map (compressedIsometry d n U).toLinearEquiv.toLinearMap = W)
    (U : unitary (ReflectionMeasure.SmallMat d)) (v : W) :
    ((layerIsometry W hW U v : W) : CompressedSpace d n) = compressedIsometry d n U v := rfl

noncomputable def projectedCoherent (W : Submodule ℂ (CompressedSpace d n)) (i : Fin d) : W :=
  W.orthogonalProjectionOnto (referenceCoherent n i)

theorem layerIsometry_projection (W : Submodule ℂ (CompressedSpace d n))
    (hW : ∀ U : unitary (ReflectionMeasure.SmallMat d),
      W.map (compressedIsometry d n U).toLinearEquiv.toLinearMap = W)
    (U : unitary (ReflectionMeasure.SmallMat d)) (v : CompressedSpace d n) :
    layerIsometry W hW U (W.orthogonalProjectionOnto v) =
      W.orthogonalProjectionOnto (compressedIsometry d n U v) := by
  apply Subtype.ext
  rw [layerIsometry_coe]
  change compressedIsometry d n U (W.starProjection v) = W.starProjection (compressedIsometry d n U v)
  have h := (compressedIsometry d n U).toLinearIsometry.map_starProjection W v
  change _ = (W.map (compressedIsometry d n U).toLinearEquiv.toLinearMap).starProjection
    (compressedIsometry d n U v) at h
  simpa only [hW U, LinearIsometryEquiv.coe_toLinearIsometry] using h

theorem projectedCoherent_cyclic (W : Submodule ℂ (CompressedSpace d n))
    (hW : ∀ U : unitary (ReflectionMeasure.SmallMat d),
      W.map (compressedIsometry d n U).toLinearEquiv.toLinearMap = W) (i : Fin d) :
    Submodule.span ℂ (Set.range (fun U => layerIsometry W hW U (projectedCoherent W i))) = ⊤ := by
  simp only [projectedCoherent, layerIsometry_projection]
  exact span_projected_orbit_eq_top (compressedIsometry d n) W (referenceCoherent n i)
    (referenceCoherent_cyclic i)

theorem projectedCoherent_ne_zero (W : Submodule ℂ (CompressedSpace d n))
    (hW : ∀ U : unitary (ReflectionMeasure.SmallMat d),
      W.map (compressedIsometry d n U).toLinearEquiv.toLinearMap = W)
    (hne : W ≠ ⊥) (i : Fin d) : projectedCoherent W i ≠ 0 := by
  intro hz
  have h := projectedCoherent_cyclic W hW i
  simp only [hz, map_zero, Set.range_const, Submodule.span_zero_singleton] at h
  apply hne
  apply (Submodule.eq_bot_iff _).2
  intro x hx
  have hh : (⟨x,hx⟩ : W) ∈ (⊥ : Submodule ℂ W) := by rw [h]; trivial
  exact congrArg Subtype.val ((Submodule.mem_bot ℂ).1 hh)

theorem projectedCoherent_fixed (W : Submodule ℂ (CompressedSpace d n))
    (hW : ∀ U : unitary (ReflectionMeasure.SmallMat d),
      W.map (compressedIsometry d n U).toLinearEquiv.toLinearMap = W)
    (i : Fin d) (U : unitary (ReflectionMeasure.SmallMat d)) (hU : U ∈ coordinateStabilizer i) :
    layerIsometry W hW U (projectedCoherent W i) = projectedCoherent W i := by
  unfold projectedCoherent
  rw [layerIsometry_projection, referenceCoherent_fixed i hU]

/-- In a nonzero invariant layer whose symbol lies in degree k and is disjoint from degree k−1,
the projected coherent vector spans the stabilizer-fixed line. -/
theorem layer_fixed_mem_span (W : Submodule ℂ (CompressedSpace d n))
    (hW : ∀ U : unitary (ReflectionMeasure.SmallMat d),
      W.map (compressedIsometry d n U).toLinearEquiv.toLinearMap = W)
    (hne : W ≠ ⊥) {i j : Fin d} (hij : i ≠ j) (k : ℕ)
    (hDegree : W.map (physicalSphereMap d n) ≤ spherePolynomials d k)
    (hDisjoint : ∀ l, k = l+1 → Disjoint (W.map (physicalSphereMap d n)) (spherePolynomials d l))
    (x : W) (hx : ∀ U ∈ coordinateStabilizer i, layerIsometry W hW U x = x) :
    x ∈ ℂ ∙ projectedCoherent W i := by
  let P := physicalSphereMap d n
  let v := projectedCoherent W i
  have hF : P (v : CompressedSpace d n) ∈ W.map P := ⟨v, v.property, rfl⟩
  have hG : P (x : CompressedSpace d n) ∈ W.map P := ⟨x, x.property, rfl⟩
  have hInvF : SphereRayInvariant i (P (v : CompressedSpace d n)) := by
    apply physicalSphereMap_fixed i
    intro U hU
    exact congrArg Subtype.val (projectedCoherent_fixed W hW i U hU)
  have hInvG : SphereRayInvariant i (P (x : CompressedSpace d n)) := by
    apply physicalSphereMap_fixed i
    intro U hU
    exact congrArg Subtype.val (hx U hU)
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  have hP : Function.Injective P := physicalSphereMap_injective d n hd
  have hnz : P (v : CompressedSpace d n) ≠ 0 := by
    intro hz
    apply projectedCoherent_ne_zero W hW hne i
    apply Subtype.ext
    apply hP
    simpa only [Submodule.coe_zero, map_zero] using hz
  have hspan : P (x : CompressedSpace d n) ∈ ℂ ∙ P (v : CompressedSpace d n) := by
    cases k with
    | zero => exact sphereRayInvariant_zero_mem_span hij (hDegree hF) (hDegree hG) hInvF hInvG hnz
    | succ l =>
      exact sphereRayInvariant_layer_mem_span hij l hDegree (hDisjoint l rfl)
        hF hG hInvF hInvG hnz
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.1 hspan
  apply Submodule.mem_span_singleton.2
  refine ⟨c, ?_⟩
  apply Subtype.ext
  apply hP
  change P (c • (v : CompressedSpace d n)) = P (x : CompressedSpace d n)
  rw [map_smul, hc]

/-- Every such physical layer is irreducible. -/
theorem layer_irreducible (W : Submodule ℂ (CompressedSpace d n))
    (hW : ∀ U : unitary (ReflectionMeasure.SmallMat d),
      W.map (compressedIsometry d n U).toLinearEquiv.toLinearMap = W)
    (hne : W ≠ ⊥) {i j : Fin d} (hij : i ≠ j) (k : ℕ)
    (hDegree : W.map (physicalSphereMap d n) ≤ spherePolynomials d k)
    (hDisjoint : ∀ l, k = l+1 → Disjoint (W.map (physicalSphereMap d n)) (spherePolynomials d l))
    (V : Submodule ℂ W) (hV : ∀ U,
      V.map (layerIsometry W hW U).toLinearEquiv.toLinearMap = V) : V = ⊥ ∨ V = ⊤ := by
  have hFix (x : W) (hx : ∀ U ∈ coordinateStabilizer i, layerIsometry W hW U x = x) :
      x ∈ ℂ ∙ projectedCoherent W i := layer_fixed_mem_span W hW hne hij k hDegree hDisjoint x hx
  exact eq_bot_or_eq_top_of_cyclic_fixed_line (E := W) (layerIsometry W hW) (projectedCoherent W i)
    (coordinateStabilizer i) (projectedCoherent_cyclic W hW i)
    (projectedCoherent_fixed W hW i) hFix V hV

end ReflectionEntropy
