import CompressedOrbitCovariance
import PhysicalBlockCharpoly

open Matrix MeasureTheory
open scoped InnerProductSpace

namespace ReflectionEntropy

open ReflectionMeasure ReflectionHarmonics

/-- A unitary-invariant subspace has fixed projected norm along a physical orbit. -/
theorem projection_norm_compressedIsometry {d n : ℕ} (W : Submodule ℂ (PhysicalSpace d n))
    (hW : ∀ U : unitary (SmallMat d),
      W.map (compressedIsometry d n U).toLinearEquiv.toLinearMap = W)
    (U : unitary (SmallMat d)) (v : PhysicalSpace d n) :
    ‖W.starProjection (compressedIsometry d n U v)‖ = ‖W.starProjection v‖ := by
  let T := compressedIsometry d n U
  have he (V : Submodule ℂ (PhysicalSpace d n))
      (hV : W.map T.toLinearEquiv.toLinearMap = V) :
      V.starProjection (T v) = T (W.starProjection v) := by
    subst V
    simpa only [T.symm_apply_apply] using Submodule.starProjection_map_apply T W (T v)
  change ‖W.starProjection (T v)‖ = _
  have he := he W (hW U)
  rw [he, T.norm_map]

/-- Sum of the compressed covariance expectations in an orthonormal basis of an invariant subspace. -/
theorem compressedDensity_sector_trace {d n : ℕ} (i : Fin d)
    (W : Submodule ℂ (PhysicalSpace d n))
    (hW : ∀ U : unitary (SmallMat d),
      W.map (compressedIsometry d n U).toLinearEquiv.toLinearMap = W)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ W) :
    (∑ a, ⟪(b a : PhysicalSpace d n),
        (compressedDensity d n).toEuclideanLin (b a : W)⟫_ℂ) =
      (‖W.starProjection (compressedProbe n (referenceCoordinates i))‖ ^ 2 : ℝ) := by
  classical
  have hd : 0 < d := i.isLt.pos
  let μ := ballProbability d
  let g (a : ι) (x : Coordinates d) : ℂ :=
    (‖⟪(b a : PhysicalSpace d n), compressedProbe n x⟫_ℂ‖ ^ 2 : ℝ)
  have he (a : ι) := covariance_expectation μ (compressedAmplitude n)
    (compressedAmplitude_products_integrable hd) (b a : PhysicalSpace d n)
  change (∑ a, ⟪(b a : PhysicalSpace d n),
    (compressedDensity d n).toEuclideanLin (b a : W)⟫_ℂ) = _
  rw [compressedDensity_eq_ball_covariance d n hd]
  have hExpectation (a : ι) :
      ⟪(b a : PhysicalSpace d n), (covariance μ (compressedAmplitude n)).toEuclideanLin
        (b a : W)⟫_ℂ = ∫ x, g a x ∂μ := (he a).1
  calc
    _ = ∑ a, ∫ x, g a x ∂μ :=
      Finset.sum_congr rfl (fun a _ => hExpectation a)
    _ = _ := ?_
  have hg (a : ι) : Integrable (g a) μ := (he a).2
  rw [← integral_finsetSum _ (fun a _ => hg a)]
  have : Nonempty (Fin d × Fin 2) := ⟨(i, 0)⟩
  have hag : (fun x => ∑ a, g a x) =ᵐ[μ] fun _ =>
      ((‖W.starProjection (compressedProbe n (referenceCoordinates i))‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [ballProbability_ae_ne_zero d] with x hx
    have hParseval :
        (∑ a, ‖⟪(b a : PhysicalSpace d n), compressedProbe n x⟫_ℂ‖ ^ 2) =
          ‖W.starProjection (compressedProbe n x)‖ ^ 2 := by
      have hp := b.sum_sq_norm_inner_right (W.orthogonalProjectionOnto (compressedProbe n x))
      change (∑ a, ‖⟪b a, W.orthogonalProjectionOnto (compressedProbe n x)⟫_ℂ‖ ^ 2) =
        ‖W.orthogonalProjectionOnto (compressedProbe n x)‖ ^ 2 at hp
      simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at hp
      exact hp
    change (∑ a, ((‖⟪(b a : PhysicalSpace d n), compressedProbe n x⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) = _
    rw [← Complex.ofReal_sum, hParseval]
    obtain ⟨U, hU⟩ := compressedProbe_in_orbit (n := n) i hx
    rw [hU, projection_norm_compressedIsometry W hW]
  rw [integral_congr_ae hag]
  simp [μ]

/-- If the covariance acts as a scalar on an invariant sector, its mass is the
squared norm of the projection of the normalized axis reflection. -/
theorem compressedDensity_sector_mass {d n : ℕ} (i : Fin d)
    (W : Submodule ℂ (PhysicalSpace d n))
    (hW : ∀ U : unitary (SmallMat d),
      W.map (compressedIsometry d n U).toLinearEquiv.toLinearMap = W)
    (c : ℝ) (hc : ∀ v ∈ W, (compressedDensity d n).toEuclideanLin v = (c : ℂ) • v) :
    c * (Module.finrank ℂ W : ℝ) =
      ‖W.starProjection (compressedProbe n (referenceCoordinates i))‖ ^ 2 := by
  apply Complex.ofReal_injective
  let b := stdOrthonormalBasis ℂ W
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, ← compressedDensity_sector_trace i W hW b]
  have hb (a : Fin (Module.finrank ℂ W)) :
      ⟪(b a : PhysicalSpace d n), (compressedDensity d n).toEuclideanLin (b a : W)⟫_ℂ =
        (c : ℂ) := by
    rw [hc _ (b a).property, inner_smul_right]
    change (c : ℂ) * ⟪b a, b a⟫_ℂ = c
    simp [orthonormal_iff_ite.mp b.orthonormal]
  change _ = ∑ a, ⟪(b a : PhysicalSpace d n), (compressedDensity d n).toEuclideanLin (b a : W)⟫_ℂ
  simp_rw [hb]
  simp [mul_comm]


theorem sectorEigenvalue_eq_reference_mass {d n : ℕ} (hd : 3 ≤ d) (i : Fin d)
    (k : Fin (n + 1)) :
    (harmonicMultiplicity d k.val : ℝ) * sectorEigenvalue hd k =
      ‖(physicalHarmonicSector d n k).starProjection
        (compressedProbe n (referenceCoordinates i))‖ ^ 2 := by
  have hd' : 0 < d := by omega
  have h := compressedDensity_sector_mass i (physicalHarmonicSector d n k)
    (physicalHarmonicSector_map_eq hd' k) (sectorEigenvalue hd k)
    (fun _ hx => sectorEigenvalue_action hd k hx)
  rw [finrank_physicalHarmonicSector hd' k, mul_comm] at h
  exact h

/-- The axis probe with its dimension normalization removed. -/
noncomputable def unnormalizedAxisProbe {d : ℕ} (n : ℕ) (i : Fin d) : PhysicalSpace d n :=
  (Real.sqrt (ReflectionMeasure.dimension d n : ℝ) : ℂ) •
    compressedProbe n (referenceCoordinates i)

theorem dimension_eq_candidateDimension {d : ℕ} (hd : 3 ≤ d) (n : ℕ) :
    (ReflectionMeasure.dimension d n : ℝ) = candidateDimension (d - 2) n := by
  unfold ReflectionMeasure.dimension candidateDimension
  have h₁ : n + (d - 2) + 1 = n + d - 1 := by omega
  have h₂ : d - 2 + 1 = d - 1 := by omega
  rw [h₁, h₂]

theorem sectorEigenvalue_eq_unnormalized_axis_mass {d n : ℕ} (hd : 3 ≤ d) (i : Fin d)
    (k : Fin (n + 1)) :
    (harmonicMultiplicity d k.val : ℝ) * sectorEigenvalue hd k =
      ‖(physicalHarmonicSector d n k).starProjection (unnormalizedAxisProbe n i)‖ ^ 2 /
        candidateDimension (d - 2) n := by
  have hpos : 0 < (ReflectionMeasure.dimension d n : ℝ) := by
    unfold ReflectionMeasure.dimension
    exact_mod_cast Nat.choose_pos (by omega : d - 1 ≤ n + d - 1)
  rw [sectorEigenvalue_eq_reference_mass hd i k, ← dimension_eq_candidateDimension hd n,
    unnormalizedAxisProbe, map_smul, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hpos.le]
  exact (eq_div_iff hpos.ne').mpr (mul_comm _ _)


end ReflectionEntropy
