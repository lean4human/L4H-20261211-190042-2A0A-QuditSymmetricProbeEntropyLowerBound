import ZonalMass
import ReferenceZonalProbe
import FrozenBlockEntropy

open ReflectionHarmonics

namespace ReflectionEntropy

theorem exact_sector_mass {d n : ℕ} (hd : 3 ≤ d) (k : Fin (n+1)) :
    (harmonicMultiplicity d k.val : ℝ) * sectorEigenvalue hd k =
      candidateWeight (d-2) n k.val := by
  have hd' : 0 < d := by omega
  let i : Fin d := ⟨0,hd'⟩
  let j : Fin d := ⟨1,by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; contradiction
  obtain ⟨Q,hdeg,horth,hnorm,hoverlap⟩ :=
    reflection_weighted_coefficients (d-2) n k.val (by omega) (by omega)
  have hpos : 0 < candidateNorm (d-2) n k.val := by unfold candidateNorm; positivity
  have hNorm : 0 < ∑ r ∈ Finset.range (n+1), occupationWeight (d-2) n r * (Q.eval (r:ℝ))^2 := by rwa [hnorm]
  rw [sectorEigenvalue_eq_unnormalized_axis_mass hd i k, unnormalizedAxisProbe_eq_zonal,
    ← show reflectionZonal n i = WithLp.toLp 2 (zonalVector (n := n) i (fun r => (-1:ℂ)^r)) from rfl,
    projection_reflection_eq_ratio hd i j hij k Q hdeg.le horth hNorm, hoverlap, hnorm]
  rw [candidateWeight, mul_pow, ← pow_mul, Nat.mul_comm k.val 2, pow_mul]
  norm_num
  ring

theorem exact_frozen_blockCharpoly (d n : ℕ) (hd : 3 ≤ d) :
    ∃ z : ℕ, @Matrix.charpoly _ _ _ (Classical.decEq _) _ (ReflectionMeasure.density d n) =
      blockCharpoly (d-2) n z := by
  obtain ⟨z,h⟩ := frozen_charpoly_of_sectorMass (n:=n) hd (exact_sector_mass hd)
  refine ⟨z,?_⟩
  let I := ReflectionMeasure.ProbeIndex d n
  have he : (Classical.decEq I) = (inferInstance : DecidableEq I) := Subsingleton.elim _ _
  rw [he]
  exact h

end ReflectionEntropy
