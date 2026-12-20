import SphereCovariance

open Matrix MeasureTheory Metric Set
open scoped BigOperators ENNReal ComplexOrder

namespace ReflectionMeasure

abbrev SmallMat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- The real coordinates of a complex vector, with real and imaginary parts. -/
noncomputable def coordinateEquiv (d : ℕ) : Coordinates d ≃ₗ[ℝ] (Fin d → ℂ) where
  toFun := coordinate
  invFun z ij := if ij.2=0 then (z ij.1).re else (z ij.1).im
  left_inv x := by
    funext ⟨i,j⟩
    fin_cases j <;> simp [coordinate]
  right_inv z := by
    funext i
    apply Complex.ext <;> simp [coordinate]
  map_add' x y := by
    funext i
    apply Complex.ext <;> simp [coordinate]
  map_smul' r x := by
    funext i
    apply Complex.ext <;> simp [coordinate]

theorem radiusSquared_dot {d : ℕ} (x : Coordinates d) :
    star (coordinate x) ⬝ᵥ coordinate x = (radiusSquared x : ℂ) := by
  unfold dotProduct radiusSquared
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (starRingEnd ℂ) (coordinate x i) * coordinate x i = _
  rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm, norm_coordinate_sq]

theorem dotProduct_unitary {d : ℕ} {U : SmallMat d} (hU : Uᴴ * U=1) (z : Fin d → ℂ) :
    star (U *ᵥ z) ⬝ᵥ (U *ᵥ z) = star z ⬝ᵥ z := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]

noncomputable def complexUnitaryEquiv {d : ℕ} (U : SmallMat d)
    (hU : Uᴴ * U=1) (hU' : U * Uᴴ=1) : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ) :=
  LinearEquiv.ofLinearMap U.mulVecLin Uᴴ.mulVecLin
    (by
      apply LinearMap.ext
      intro z
      change U *ᵥ (Uᴴ *ᵥ z) = z
      rw [Matrix.mulVec_mulVec, hU', Matrix.one_mulVec])
    (by
      apply LinearMap.ext
      intro z
      change Uᴴ *ᵥ (U *ᵥ z) = z
      rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec])

noncomputable def coordinateTransport {d : ℕ} (U : SmallMat d)
    (hU : Uᴴ * U=1) (hU' : U * Uᴴ=1) : Coordinates d ≃ₗ[ℝ] Coordinates d :=
  (coordinateEquiv d).trans (((complexUnitaryEquiv U hU hU').restrictScalars ℝ).trans
    (coordinateEquiv d).symm)

theorem coordinate_transport {d : ℕ} (U : SmallMat d)
    (hU : Uᴴ * U=1) (hU' : U * Uᴴ=1) (x : Coordinates d) :
    coordinate (coordinateTransport U hU hU' x) = U *ᵥ coordinate x := by
  change coordinateEquiv d ((coordinateEquiv d).symm (U *ᵥ coordinate x)) = _
  exact (coordinateEquiv d).apply_symm_apply _

theorem radius_transport {d : ℕ} (U : SmallMat d)
    (hU : Uᴴ * U=1) (hU' : U * Uᴴ=1) (x : Coordinates d) :
    radiusSquared (coordinateTransport U hU hU' x) = radiusSquared x := by
  apply Complex.ofReal_injective
  rw [← radiusSquared_dot, coordinate_transport, dotProduct_unitary hU, radiusSquared_dot]

noncomputable def euclideanTransport {d : ℕ} (U : SmallMat d)
    (hU : Uᴴ * U=1) (hU' : U * Uᴴ=1) : Euc d ≃ₗᵢ[ℝ] Euc d where
  toLinearEquiv :=
    (WithLp.linearEquiv 2 ℝ (Coordinates d)).trans
      ((coordinateTransport U hU hU').trans (WithLp.linearEquiv 2 ℝ (Coordinates d)).symm)
  norm_map' x := by
    change ‖(WithLp.toLp 2 (coordinateTransport U hU hU' (WithLp.ofLp x)) : Euc d)‖ = ‖x‖
    have he : ‖(WithLp.toLp 2 (coordinateTransport U hU hU' (WithLp.ofLp x)) : Euc d)‖^2 = ‖x‖^2 := by
      rw [norm_sq_eq_radius, radius_transport, ← norm_sq_eq_radius]
    nlinarith [norm_nonneg x, norm_nonneg (WithLp.toLp 2 (coordinateTransport U hU hU' (WithLp.ofLp x)) : Euc d)]

theorem coordinateTransport_preserves_volume {d : ℕ} (U : SmallMat d)
    (hU : Uᴴ * U=1) (hU' : U * Uᴴ=1) :
    MeasurePreserving (coordinateTransport U hU hU') volume volume := by
  let F := euclideanTransport U hU hU'
  have ht : MeasurePreserving (WithLp.toLp 2 : Coordinates d → Euc d) :=
    PiLp.volume_preserving_toLp _
  have hs : MeasurePreserving (WithLp.ofLp : Euc d → Coordinates d) :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _
  exact hs.comp (F.measurePreserving.comp ht)

theorem coordinateTransport_preserves_ball {d : ℕ} (U : SmallMat d)
    (hU : Uᴴ * U=1) (hU' : U * Uᴴ=1) :
    MeasurePreserving (coordinateTransport U hU hU') (ballProbability d) (ballProbability d) := by
  have hp := coordinateTransport_preserves_volume U hU hU'
  have hm : MeasurableSet {x : Coordinates d | radiusSquared x < 1} :=
    (radiusSquared_continuous d).measurable measurableSet_Iio
  have he : (coordinateTransport U hU hU') ⁻¹' {x : Coordinates d | radiusSquared x < 1} =
      {x : Coordinates d | radiusSquared x < 1} := by
    ext x
    change radiusSquared (coordinateTransport U hU hU' x) < 1 ↔ radiusSquared x < 1
    rw [radius_transport]
  have hr := hp.restrict_preimage hm
  rw [he] at hr
  exact hr.smul_measure (restrictedVolume d Set.univ)⁻¹


end ReflectionMeasure
