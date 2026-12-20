import FrozenCovariance

open MeasureTheory Metric Set
open scoped BigOperators ENNReal Pointwise

namespace ReflectionMeasure

section Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- The angular coordinate of a vector, with a specified value at the origin. -/
noncomputable def direction (fallback : sphere (0 : E) 1) (x : E) : sphere (0 : E) 1 :=
  by
    classical
    exact if hx : x ≠ 0 then (homeomorphUnitSphereProd E ⟨x,hx⟩).1 else fallback

omit [MeasurableSpace E] [BorelSpace E] in
theorem direction_coe (fallback : sphere (0 : E) 1) {x : E} (hx : x ≠ 0) :
    (direction fallback x : E)=‖x‖⁻¹ • x := by
  classical
  rw [direction, dite_eq_left hx]
  exact homeomorphUnitSphereProd_apply_fst_coe _ _

theorem direction_measurable (fallback : sphere (0 : E) 1) :
    Measurable (direction fallback) := by
  classical
  suffices h : Measurable (fun x => (direction fallback x : E)) from h.subtype_mk
  rw [show (fun x => (direction fallback x : E)) =
    fun x => if x ≠ 0 then ‖x‖⁻¹ • x else (fallback : E) from by
      funext x
      by_cases hx : x = 0
      · simp [direction, hx]
      · simp [direction_coe fallback hx, hx]]
  exact Measurable.ite (measurableSet_singleton 0).compl (by fun_prop) measurable_const

omit [MeasurableSpace E] [BorelSpace E] in
private theorem direction_cone (fallback : sphere (0 : E) 1)
    (s : Set (sphere (0 : E) 1)) :
    (direction fallback ⁻¹' s ∩ ball (0 : E) 1) \ {0} =
      Ioo (0 : ℝ) 1 • ((↑) '' s : Set E) := by
  ext x
  constructor
  · rintro ⟨⟨hs,hb⟩,hx⟩
    have hx' : x ≠ 0 := hx
    refine ⟨‖x‖, ⟨norm_pos_iff.mpr hx', mem_ball_zero_iff.mp hb⟩, direction fallback x,
      ⟨direction fallback x, hs, rfl⟩, ?_⟩
    change ‖x‖ • (direction fallback x : E) = x
    rw [direction_coe fallback hx', smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx'), one_smul]
  · rintro ⟨r,hr,u,⟨y,hy,rfl⟩,rfl⟩
    have hy₁ : ‖(y : E)‖=1 := mem_sphere_zero_iff_norm.mp y.property
    have hn : ‖r • (y : E)‖=r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, hy₁, mul_one]
    have hx : r • (y : E) ≠ 0 := by rw [← norm_ne_zero_iff, hn]; exact hr.1.ne'
    change r • (y : E) ∈ (direction fallback ⁻¹' s ∩ ball (0 : E) 1) \ {0}
    refine ⟨⟨?_, mem_ball_zero_iff.mpr (by simpa only [hn] using hr.2)⟩,hx⟩
    have he : direction fallback (r • (y : E)) = y := by
      apply Subtype.ext
      rw [direction_coe fallback hx, hn, smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul]
    rwa [mem_preimage, he]

variable [FiniteDimensional ℝ E] [Nontrivial E]

noncomputable def normalizedSphere (μ : Measure E) : Measure (sphere (0 : E) 1) :=
  (μ.toSphere univ)⁻¹ • μ.toSphere

theorem map_normalized_ball_direction
    (μ : Measure E) [μ.IsAddHaarMeasure] (fallback : sphere (0 : E) 1) :
    Measure.map (direction fallback) ((μ (ball 0 1))⁻¹ • μ.restrict (ball 0 1)) =
      normalizedSphere μ := by
  have hm := direction_measurable fallback
  have hc : (Module.finrank ℝ E : ℝ≥0∞) ≠ 0 := by
    simp [Module.finrank_pos.ne']
  have hc' : (Module.finrank ℝ E : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  ext s hs
  rw [Measure.map_apply hm hs, Measure.smul_apply, Measure.restrict_apply (hm hs)]
  rw [← measure_sdiff_null (μ := μ) (s := direction fallback ⁻¹' s ∩ ball (0 : E) 1)
    (measure_singleton (0:E)), direction_cone]
  rw [normalizedSphere, Measure.smul_apply, μ.toSphere_apply_univ, μ.toSphere_apply' hs]
  simp only [smul_eq_mul]
  rw [ENNReal.mul_inv (Or.inl hc) (Or.inl hc')]
  let m : ℝ≥0∞ := μ (ball (0:E) 1)
  let k : ℝ≥0∞ := Module.finrank ℝ E
  let l : ℝ≥0∞ := μ (Ioo (0:ℝ) 1 • Subtype.val '' s)
  change m⁻¹ * l = (k⁻¹ * m⁻¹) * (k * l)
  calc
    m⁻¹ * l = m⁻¹ * (k⁻¹ * k) * l := by rw [ENNReal.inv_mul_cancel hc hc', mul_one]
    _ = _ := by ac_rfl

end Radial

section FrozenRadial

abbrev Sphere (d : ℕ) := sphere (0 : Euc d) 1

theorem toLp_map_restrictedVolume (d : ℕ) :
    Measure.map (WithLp.toLp 2) (restrictedVolume d) = volume.restrict (ball (0 : Euc d) 1) := by
  unfold restrictedVolume
  rw [ball_preimage]
  exact ((PiLp.volume_preserving_toLp (Fin d × Fin 2)).restrict_preimage measurableSet_ball).map_eq

theorem map_ballProbability_toLp (d : ℕ) :
    Measure.map (WithLp.toLp 2) (ballProbability d) =
      (volume (ball (0 : Euc d) 1))⁻¹ • volume.restrict (ball (0 : Euc d) 1) := by
  rw [ballProbability, restrictedVolume_univ, Measure.map_smul _ (by fun_prop), toLp_map_restrictedVolume]

noncomputable def frozenDirection {d : ℕ} (fallback : Sphere d) (x : Coordinates d) : Sphere d :=
  direction fallback (WithLp.toLp 2 x)

theorem frozenDirection_measurable {d : ℕ} (fallback : Sphere d) :
    Measurable (frozenDirection fallback) :=
  (direction_measurable fallback).comp (PiLp.volume_preserving_toLp (Fin d × Fin 2)).measurable

theorem frozenDirection_map {d : ℕ} [Nontrivial (Euc d)] (fallback : Sphere d) :
    Measure.map (frozenDirection fallback) (ballProbability d) = normalizedSphere volume := by
  change Measure.map (direction fallback ∘ WithLp.toLp 2) (ballProbability d) = _
  rw [← Measure.map_map (direction_measurable fallback)
    (PiLp.volume_preserving_toLp (Fin d × Fin 2)).measurable, map_ballProbability_toLp]
  exact map_normalized_ball_direction volume fallback

end FrozenRadial


end ReflectionMeasure
