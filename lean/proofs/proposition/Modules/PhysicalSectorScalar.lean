import PhysicalSectorGeometry

open Matrix ReflectionHarmonics
open scoped InnerProductSpace BigOperators

namespace ReflectionEntropy

variable {d n : ℕ}

noncomputable def compressedDensityLinear (d n : ℕ) : Module.End ℂ (CompressedSpace d n) :=
  (compressedDensity d n).toEuclideanLin

theorem compressedDensityLinear_commute (hd : 0 < d) (U : unitary (ReflectionMeasure.SmallMat d))
    (x : CompressedSpace d n) :
    compressedDensityLinear d n (compressedIsometry d n U x) =
      compressedIsometry d n U (compressedDensityLinear d n x) := by
  have h (y : CompressedSpace d n) : compressedIsometry d n U y =
      (compressedRepresentation d n U).toEuclideanLin y := rfl
  rw [h, h]
  change ((compressedDensity d n).toEuclideanLin.comp (compressedRepresentation d n U).toEuclideanLin) x =
    ((compressedRepresentation d n U).toEuclideanLin.comp (compressedDensity d n).toEuclideanLin) x
  rw [← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same, (compressedDensity_commute n hd U).eq]

noncomputable def sectorIsometry (hd : 0 < d) (k : Fin (n+1))
    (U : unitary (ReflectionMeasure.SmallMat d)) :
    physicalHarmonicSector d n k ≃ₗᵢ[ℂ] physicalHarmonicSector d n k :=
  layerIsometry _ (physicalHarmonicSector_map_eq hd k) U

noncomputable def sectorCompression (d n : ℕ) (j k : Fin (n+1)) :
    physicalHarmonicSector d n k →ₗ[ℂ] physicalHarmonicSector d n j :=
  ((physicalHarmonicSector d n j).orthogonalProjectionOnto.toLinearMap.comp
    (compressedDensityLinear d n)).comp (physicalHarmonicSector d n k).subtype

private theorem sectorCompression_apply (j k : Fin (n+1)) (x : physicalHarmonicSector d n k) :
    sectorCompression d n j k x = (physicalHarmonicSector d n j).orthogonalProjectionOnto
      (compressedDensityLinear d n x) := rfl

theorem sectorCompression_intertwines (hd : 0 < d) (j k : Fin (n+1))
    (U : unitary (ReflectionMeasure.SmallMat d)) (x : physicalHarmonicSector d n k) :
    sectorCompression d n j k (sectorIsometry hd k U x) =
      sectorIsometry hd j U (sectorCompression d n j k x) := by
  rw [sectorCompression_apply, sectorCompression_apply]
  change _ = layerIsometry (physicalHarmonicSector d n j)
    (physicalHarmonicSector_map_eq hd j) U _
  rw [layerIsometry_projection]
  change (physicalHarmonicSector d n j).orthogonalProjectionOnto
    (compressedDensityLinear d n (compressedIsometry d n U x)) = _
  rw [compressedDensityLinear_commute hd]

theorem sectorCompression_offdiag_zero (hd : 3 ≤ d) {j k : Fin (n+1)} (hjk : j ≠ k) :
    sectorCompression d n j k = 0 := by
  have hd' : 0 < d := by omega
  have hDim : Module.finrank ℂ (physicalHarmonicSector d n k) ≠
      Module.finrank ℂ (physicalHarmonicSector d n j) := by
    rw [finrank_physicalHarmonicSector hd', finrank_physicalHarmonicSector hd',
      harmonicMultiplicity_eq_spectral hd, harmonicMultiplicity_eq_spectral hd]
    intro h
    exact hjk (Fin.ext ((spectralMultiplicity_strictMono (d-2)).injective h.symm))
  exact intertwiner_eq_zero_of_finrank_ne
    (E := physicalHarmonicSector d n k) (F := physicalHarmonicSector d n j)
    (sectorIsometry hd' k) (sectorIsometry hd' j) (sectorCompression d n j k)
    (physicalHarmonicSector_irreducible hd k) (physicalHarmonicSector_irreducible hd j) hDim
    (sectorCompression_intertwines hd' j k)

private theorem compressedDensity_sector_projection_eq (hd : 3 ≤ d) (k : Fin (n+1))
    (x : physicalHarmonicSector d n k) :
    compressedDensityLinear d n x = (sectorCompression d n k k x : CompressedSpace d n) := by
  let W := physicalHarmonicSector d n
  let y := compressedDensityLinear d n x
  have hd' : 0 < d := by omega
  have hy : y ∈ ⨆ j, W j := by
    rw [physicalHarmonicSector_iSup hd' n]
    trivial
  have hsum := (physicalHarmonicSector_orthogonalFamily hd' n).sum_projection_of_mem_iSup y hy
  change (∑ j, (W j).starProjection y) = y at hsum
  calc
    _ = ∑ j, (W j).starProjection y := hsum.symm
    _ = (W k).starProjection y := by
      apply Finset.sum_eq_single k
      · intro j _ hj
        have h := LinearMap.congr_fun (sectorCompression_offdiag_zero hd hj) x
        change (W j).orthogonalProjectionOnto y = 0 at h
        exact congrArg Subtype.val h
      · simp
    _ = _ := rfl

theorem compressedDensity_sector_invariant (hd : 3 ≤ d) (k : Fin (n+1))
    {x : CompressedSpace d n} (hx : x ∈ physicalHarmonicSector d n k) :
    compressedDensityLinear d n x ∈ physicalHarmonicSector d n k := by
  rw [compressedDensity_sector_projection_eq hd k (⟨x,hx⟩ : physicalHarmonicSector d n k)]
  exact (sectorCompression d n k k ⟨x,hx⟩).property

/-- The compressed density acts by a scalar throughout each of the physical harmonic sectors. -/
theorem compressedDensity_sector_scalar (hd : 3 ≤ d) (k : Fin (n+1)) :
    ∃ c : ℂ, ∀ x ∈ physicalHarmonicSector d n k, compressedDensityLinear d n x = c • x := by
  have hd' : 0 < d := by omega
  let W := physicalHarmonicSector d n k
  let i : Fin d := ⟨0,hd'⟩
  let j : Fin d := ⟨1,by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; contradiction
  let v := projectedCoherent W i
  have hFix (x : W) (hx : ∀ U ∈ coordinateStabilizer i, sectorIsometry hd' k U x = x) :
      x ∈ ℂ ∙ v :=
    layer_fixed_mem_span W (physicalHarmonicSector_map_eq hd' k)
      (physicalHarmonicSector_nonzero hd k) hij k.val (physicalHarmonicSector_degree k)
      (physicalHarmonicSector_disjoint_predecessor hd' k) x hx
  obtain ⟨c, hc⟩ := linearMap_eq_smul_of_cyclic_fixed_line (E := W)
    (sectorIsometry hd' k) (sectorCompression d n k k) v (coordinateStabilizer i)
    (projectedCoherent_cyclic W (physicalHarmonicSector_map_eq hd' k) i)
    (sectorCompression_intertwines hd' k k)
    (projectedCoherent_fixed W (physicalHarmonicSector_map_eq hd' k) i) hFix
  refine ⟨c, fun x hx => ?_⟩
  have he := congrArg Subtype.val (LinearMap.congr_fun hc (⟨x,hx⟩ : W))
  exact (compressedDensity_sector_projection_eq hd k ⟨x,hx⟩).trans he

end ReflectionEntropy
