import ZonalFiltration
import PhysicalSectorGeometry

open ReflectionHarmonics
open scoped InnerProductSpace

namespace ReflectionEntropy

theorem physicalFiltration_le_sectors {d n k : ℕ} (hd : 0 < d) (hk : k ≤ n)
    (x : CompressedSpace d n) (hx : physicalSphereMap d n x ∈ spherePolynomials d k) :
    x ∈ ⨆ j : {j : Fin (n+1) // j.val ≤ k}, physicalHarmonicSector d n j.val := by
  obtain ⟨g,hg⟩ := hx
  obtain ⟨h, ⟨hh,hsum⟩, _⟩ := fischer_decomposition hd g.property
  let j (l : Fin (k+1)) : Fin (n+1) := ⟨k-l.val, by omega⟩
  let h' (l : Fin (k+1)) : harmonicSpace d (j l).val :=
    ⟨⟨h l, (hh l).1⟩, (mem_harmonicSpace _).mpr (hh l).2⟩
  let y (l : Fin (k+1)) := physicalHarmonicLift d n (j l) (h' l)
  have he : x = ∑ l, y l := by
    apply physicalSphereMap_injective d n hd
    rw [map_sum]
    funext v
    rw [Finset.sum_apply]
    have hv := congrFun hg v
    change evaluateAt v.val (g : Poly d) = physicalSphereMap d n x v at hv
    rw [← hv, hsum, map_sum]
    apply Finset.sum_congr rfl
    intro l _
    change evaluateAt v.val (radius d ^ l.val * h l) =
      evaluateAt v.val (physicalPolynomial d n (physicalHarmonicLift d n (j l) (h' l)) : Poly d)
    rw [physicalHarmonicLift_symbol, evaluateAt_radius_pow_mul v.val v.property,
      evaluateAt_radius_pow_mul v.val v.property]
  rw [he]
  apply Submodule.sum_mem
  intro l _
  exact (le_iSup (fun j : {j : Fin (n+1) // j.val ≤ k} => physicalHarmonicSector d n j.val)
    ⟨j l, by dsimp [j]; omega⟩) ⟨h' l,rfl⟩

theorem projection_zero_of_filtration_lt {d n : ℕ} (hd : 0 < d) (j k : Fin (n+1))
    (hjk : j.val < k.val) (x : CompressedSpace d n)
    (hx : physicalSphereMap d n x ∈ spherePolynomials d j.val) :
    (physicalHarmonicSector d n k).starProjection x = 0 := by
  have hmem := physicalFiltration_le_sectors hd (show j.val ≤ n by omega) x hx
  have hor : (⨆ l : {l : Fin (n+1) // l.val ≤ j.val}, physicalHarmonicSector d n l.val) ⟂
      physicalHarmonicSector d n k := by
    rw [Submodule.isOrtho_iSup_left]
    intro l
    apply (physicalHarmonicSector_orthogonalFamily hd n).isOrtho
    intro he
    have hval := congrArg Fin.val he
    have hp := l.property
    omega
  rw [Submodule.starProjection_apply_eq_zero_iff]
  exact hor.le hmem


end ReflectionEntropy
