import PhysicalSectorScalar
import FrozenBlockEntropy

open Matrix ReflectionHarmonics
open scoped BigOperators InnerProductSpace ComplexOrder

namespace ReflectionEntropy

variable {d n : ℕ}

theorem compressedDensity_posSemidef (d n : ℕ) : (compressedDensity d n).PosSemidef :=
  (ReflectionMeasure.density_psd d n).conjTranspose_mul_mul_same _

/-- Every scalar action on a nonzero sector has a real, nonnegative eigenvalue. -/
theorem sector_scalar_nonneg {k : Fin (n+1)} (hd : 3 ≤ d) {c : ℂ}
    (hc : ∀ x ∈ physicalHarmonicSector d n k, compressedDensityLinear d n x = c • x) :
    0 ≤ c := by
  let v := projectedCoherent (physicalHarmonicSector d n k) (⟨0,by omega⟩ : Fin d)
  have hv : v ≠ 0 := projectedCoherent_ne_zero _ (physicalHarmonicSector_map_eq (by omega) k)
    (physicalHarmonicSector_nonzero hd k) _
  let x : CompressedSpace d n := v.val
  have hx : x ≠ 0 := fun h => hv (Subtype.ext h)
  have h : 0 ≤ ⟪x, compressedDensityLinear d n x⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact (compressedDensity_posSemidef d n).dotProduct_mulVec_nonneg x.ofLp
  rw [hc x v.property, inner_smul_right, inner_self_eq_norm_sq_to_K] at h
  have hp : 0 < ‖x‖^2 := sq_pos_of_pos (norm_pos_iff.2 hx)
  change 0 ≤ c * (Complex.ofReal ‖x‖)^2 at h
  rw [← Complex.ofReal_pow] at h
  have hr := Complex.nonneg_iff.1 h
  obtain ⟨hre,him⟩ := hr
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, zero_add] at hre him
  exact Complex.nonneg_iff.2 ⟨nonneg_of_mul_nonneg_left hre hp,
    (mul_eq_zero.1 him.symm).resolve_right hp.ne' |>.symm⟩

noncomputable def sectorEigenvalue (hd : 3 ≤ d) (k : Fin (n+1)) : ℝ :=
  (compressedDensity_sector_scalar hd k).choose.re

theorem sectorEigenvalue_nonneg (hd : 3 ≤ d) (k : Fin (n+1)) : 0 ≤ sectorEigenvalue hd k :=
  (Complex.nonneg_iff.1 (sector_scalar_nonneg hd (compressedDensity_sector_scalar hd k).choose_spec)).1

theorem sectorEigenvalue_action (hd : 3 ≤ d) (k : Fin (n+1))
    {x : CompressedSpace d n} (hx : x ∈ physicalHarmonicSector d n k) :
    compressedDensityLinear d n x = (sectorEigenvalue hd k : ℂ) • x := by
  have h := (compressedDensity_sector_scalar hd k).choose_spec
  have hc := Complex.eq_re_of_ofReal_le (r := 0)
    (z := (compressedDensity_sector_scalar hd k).choose) (by
    simpa only [Complex.ofReal_zero] using sector_scalar_nonneg hd h)
  rw [h x hx, hc]
  rfl

private theorem linearMap_toMatrix_of_scalar_basis {ι E : Type*}
    [Fintype ι] [DecidableEq ι] [AddCommGroup E] [Module ℂ E]
    (b : Module.Basis ι ℂ E) (T : E →ₗ[ℂ] E) (c : ι → ℂ)
    (h : ∀ j, T (b j) = c j • b j) :
    LinearMap.toMatrix b b T = Matrix.diagonal c := by
  ext i j
  rw [LinearMap.toMatrix_apply, h j, map_smul,
    Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, Matrix.diagonal_apply]
  split_ifs <;> simp_all [smul_eq_mul]

private theorem compressedDensity_to_harmonicBasis (hd : 3 ≤ d) :
    let b := physicalHarmonicBasis (by omega : 0 < d) n
    LinearMap.toMatrix b.toBasis b.toBasis (compressedDensityLinear d n) =
      Matrix.diagonal (fun a => (sectorEigenvalue hd a.1 : ℂ)) := by
  dsimp only
  refine linearMap_toMatrix_of_scalar_basis (physicalHarmonicBasis (by omega : 0 < d) n).toBasis
    (compressedDensityLinear d n) _ ?_
  intro j
  simp only [OrthonormalBasis.coe_toBasis]
  exact sectorEigenvalue_action hd j.1 (physicalHarmonicBasis_mem (by omega) n j)

theorem compressedDensity_charpoly_sectors (hd : 3 ≤ d) :
    (compressedDensity d n).charpoly = ∏ k : Fin (n+1),
      (Polynomial.X - Polynomial.C (sectorEigenvalue hd k : ℂ)) ^ harmonicMultiplicity d k.val := by
  let b := physicalHarmonicBasis (by omega : 0 < d) n
  have h₁ : (compressedDensityLinear d n).charpoly = (compressedDensity d n).charpoly := by
    unfold compressedDensityLinear
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin]
  rw [← h₁, ← LinearMap.charpoly_toMatrix _ b.toBasis]
  have h := compressedDensity_to_harmonicBasis (d := d) (n := n) hd
  change LinearMap.toMatrix b.toBasis b.toBasis (compressedDensityLinear d n) = _ at h
  rw [h, Matrix.charpoly_diagonal, Fintype.prod_sigma]
  simp

/-- The only missing premise for the full characteristic polynomial is the exact mass
of the reflection probe on each harmonic sector. -/
theorem frozen_charpoly_of_sectorMass (hd : 3 ≤ d)
    (hMass : ∀ k : Fin (n+1), (harmonicMultiplicity d k.val : ℝ) * sectorEigenvalue hd k =
      candidateWeight (d-2) n k.val) :
    ∃ z : ℕ, (ReflectionMeasure.density d n).charpoly = blockCharpoly (d-2) n z := by
  refine ⟨Fintype.card (ReflectionMeasure.ProbeIndex d n)-Fintype.card (OccupationPair d n), ?_⟩
  rw [compressedDensity_charpoly d n (by omega : 0 < d), compressedDensity_charpoly_sectors hd]
  unfold blockCharpoly
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  rw [harmonicMultiplicity_eq_spectral hd]
  congr 3
  have hm := hMass k
  rw [harmonicMultiplicity_eq_spectral hd] at hm
  have hD : (spectralMultiplicity (d-2) k.val : ℝ) ≠ 0 := by exact_mod_cast
    (spectralMultiplicity_pos (d-2) k.val).ne'
  exact congrArg Complex.ofReal ((eq_div_iff hD).2 (by simpa only [mul_comm] using hm))

end ReflectionEntropy
