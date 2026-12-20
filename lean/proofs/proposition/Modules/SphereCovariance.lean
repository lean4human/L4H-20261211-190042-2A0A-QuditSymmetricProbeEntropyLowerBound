import RadialMeasure

open MeasureTheory Metric Set
open scoped BigOperators ENNReal ComplexOrder

namespace ReflectionMeasure

theorem ballProbability_ae_ne_zero (d : ℕ) [Nontrivial (Euc d)] :
    ∀ᵐ x ∂ballProbability d, x ≠ (0 : Coordinates d) := by
  rw [ae_iff]
  simp only [not_not]
  change ballProbability d {0} = 0
  have he := congrArg (fun μ : Measure (Euc d) => μ {0}) (map_ballProbability_toLp d)
  rw [Measure.map_apply (PiLp.volume_preserving_toLp (Fin d × Fin 2)).measurable
    (measurableSet_singleton 0)] at he
  have hp : (WithLp.toLp 2 : Coordinates d → Euc d) ⁻¹' {0} = {0} := by
    ext x
    simp
  rw [hp, Measure.smul_apply, Measure.restrict_apply (measurableSet_singleton 0)] at he
  have hz : volume ({(0 : Euc d)} ∩ ball 0 1) = 0 :=
    measure_mono_null inter_subset_left (measure_singleton 0)
  simpa [hz] using he

theorem coordinate_real_smul {d : ℕ} (r : ℝ) (x : Coordinates d) (i : Fin d) :
    coordinate (r • x) i = (r:ℂ) * coordinate x i := by
  apply Complex.ext <;> simp [coordinate]

theorem radiusSquared_smul {d : ℕ} (r : ℝ) (x : Coordinates d) :
    radiusSquared (r • x) = r^2 * radiusSquared x := by
  simp only [radiusSquared, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem reflection_smul {d : ℕ} (r : ℝ) (hr : r ≠ 0) (x : Coordinates d) (i j : Fin d) :
    reflection (r • x) i j = reflection x i j := by
  unfold reflection
  rw [coordinate_real_smul, coordinate_real_smul, radiusSquared_smul]
  push_cast
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
  have hc : (r:ℂ) ≠ 0 := by exact_mod_cast hr
  by_cases h : radiusSquared x = 0
  · simp [h]
  · have hc' : (radiusSquared x : ℂ) ≠ 0 := by exact_mod_cast h
    field_simp

theorem amplitude_smul {d n : ℕ} (r : ℝ) (hr : r ≠ 0)
    (x : Coordinates d) (u : ProbeIndex d n) :
    amplitude (r • x) u = amplitude x u := by
  simp only [amplitude, reflection_smul r hr]

noncomputable def sphereAmplitude {d n : ℕ} (v : Sphere d) (u : ProbeIndex d n) : ℂ :=
  amplitude (WithLp.ofLp (v : Euc d)) u

theorem sphereAmplitude_measurable {d n : ℕ} (u : ProbeIndex d n) :
    Measurable (fun x : Sphere d => sphereAmplitude x u) :=
  (amplitude_measurable u).comp
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d × Fin 2)).measurable.comp
      measurable_subtype_coe)

theorem sphereAmplitude_comp {d n : ℕ} (fallback : Sphere d) (u : ProbeIndex d n)
    {x : Coordinates d} (hx : x ≠ 0) :
    sphereAmplitude (frozenDirection fallback x) u = amplitude x u := by
  have hx' : (WithLp.toLp 2 x : Euc d) ≠ 0 := by simpa using hx
  unfold sphereAmplitude frozenDirection
  rw [direction_coe fallback hx', WithLp.ofLp_smul]
  exact amplitude_smul _ (inv_ne_zero (norm_ne_zero_iff.mpr hx')) x u

theorem density_eq_sphere_covariance (d n : ℕ) [Nontrivial (Euc d)] (fallback : Sphere d) :
    density d n = covariance (normalizedSphere volume) (sphereAmplitude (n:=n)) := by
  rw [density_eq_covariance, ← frozenDirection_map fallback, covariance_map _
    (frozenDirection fallback) (frozenDirection_measurable fallback) _
    sphereAmplitude_measurable]
  ext u v
  unfold covariance
  apply integral_congr_ae
  filter_upwards [ballProbability_ae_ne_zero d] with x hx
  simp [Function.comp_apply, sphereAmplitude_comp fallback _ hx]


end ReflectionMeasure
