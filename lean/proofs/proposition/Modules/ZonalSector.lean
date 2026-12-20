import ZonalFixedOrthogonality
import PhysicalSectorGeometry

open ReflectionHarmonics Polynomial
open scoped BigOperators InnerProductSpace

namespace ReflectionEntropy

noncomputable def zonalPolynomial {d n : ℕ} (i : Fin d) (Q : ℝ[X]) :
    CompressedSpace d n :=
  WithLp.toLp 2 (zonalVector (n:=n) i (fun r => ((Q.eval (r:ℝ):ℝ):ℂ)))

theorem zonalPolynomial_mem_sector {d n : ℕ} (hd : 3 ≤ d) (i j : Fin d) (hij : i ≠ j)
    (k : Fin (n+1)) (Q : ℝ[X]) (hdeg : Q.natDegree ≤ k.val)
    (hOrth : ∀ p : ℝ[X], p.natDegree < k.val →
      (∑ r ∈ Finset.range (n+1), occupationWeight (d-2) n r * Q.eval (r:ℝ) * p.eval (r:ℝ)) = 0) :
    zonalPolynomial (n:=n) i Q ∈ physicalHarmonicSector d n k := by
  let x := zonalPolynomial (n:=n) i Q
  let W := physicalHarmonicSector d n
  have hd' : 0 < d := by omega
  have hfil : physicalSphereMap d n x ∈ spherePolynomials d k.val :=
    physicalZonal_in_filtration (by omega) i Q hdeg
  have hFx (U : unitary (ReflectionMeasure.SmallMat d)) (hU : U ∈ coordinateStabilizer i) :
      compressedIsometry d n U x = x :=
    physicalZonal_fixed i _ U hU
  have hzero (l : Fin (n+1)) (hl : l ≠ k) : (W l).starProjection x = 0 := by
    rcases lt_or_gt_of_ne hl with hlt | hgt
    · let y := (W l).orthogonalProjectionOnto x
      have hy : physicalSphereMap d n (y : CompressedSpace d n) ∈ spherePolynomials d l.val :=
        physicalHarmonicSector_degree l ⟨y, y.property, rfl⟩
      have hFy (U : unitary (ReflectionMeasure.SmallMat d)) (hU : U ∈ coordinateStabilizer i) :
          compressedIsometry d n U (y : CompressedSpace d n) = y := by
        have h := layerIsometry_projection (W l) (physicalHarmonicSector_map_eq hd' l) U x
        rw [hFx U hU] at h
        exact congrArg Subtype.val h
      have ho := fixed_vector_orthogonal_to_zonalPolynomial hd i j hij k Q hOrth l
        (show l.val < k.val from hlt) (y : CompressedSpace d n) hy hFy
      change ⟪x, (y : CompressedSpace d n)⟫_ℂ = 0 at ho
      rw [← (W l).inner_orthogonalProjectionOnto_eq_of_mem_right y x,
        inner_self_eq_zero] at ho
      change (y : CompressedSpace d n) = 0
      exact congrArg Subtype.val ho
    · exact projection_zero_of_filtration_lt hd' k l hgt x hfil
  have hx : x ∈ ⨆ l, W l := by rw [physicalHarmonicSector_iSup hd' n]; trivial
  have hsum := (physicalHarmonicSector_orthogonalFamily hd' n).sum_projection_of_mem_iSup x hx
  have he : (W k).starProjection x = x := by
    rw [Finset.sum_eq_single k (fun l _ hl => hzero l hl) (by simp)] at hsum
    exact hsum
  exact (Submodule.starProjection_eq_self_iff.mp he)


end ReflectionEntropy
