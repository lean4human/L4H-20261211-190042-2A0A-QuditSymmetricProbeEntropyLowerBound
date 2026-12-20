import SphereCovariance
import ProbeNormalization

open MeasureTheory Matrix
open scoped BigOperators ComplexOrder

namespace ReflectionMeasure

/-- The projective direction is represented by its rank-one projector. -/
def directionProjector {d : ℕ} (v : Sphere d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.vecMulVec (coordinate (WithLp.ofLp (v : Euc d)))
    (star (coordinate (WithLp.ofLp (v : Euc d))))

theorem directionProjector_measurable {d : ℕ} :
    Measurable (directionProjector (d := d)) := by
  refine measurable_pi_iff.mpr (fun i => measurable_pi_iff.mpr (fun j => ?_))
  have hm (k : Fin d) : Measurable (fun v : Sphere d => coordinate (WithLp.ofLp (v : Euc d)) k) :=
    (coordinate_continuous k).measurable.comp
      ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d × Fin 2)).measurable.comp
        measurable_subtype_coe)
  exact (hm i).mul (Complex.continuous_conj.measurable.comp (hm j))

noncomputable def projectiveProbability (d : ℕ) : Measure (Matrix (Fin d) (Fin d) ℂ) :=
  Measure.map directionProjector (normalizedSphere (volume : Measure (Euc d)))

theorem frozenProjective_map {d : ℕ} [Nontrivial (Euc d)] (fallback : Sphere d) :
    Measure.map (directionProjector ∘ frozenDirection fallback) (ballProbability d) =
      projectiveProbability d := by
  rw [← Measure.map_map directionProjector_measurable (frozenDirection_measurable fallback),
    frozenDirection_map, projectiveProbability]

noncomputable def projectorAmplitude {d n : ℕ} (P : Matrix (Fin d) (Fin d) ℂ)
    (u : ProbeIndex d n) : ℂ :=
  (∑ σ : Equiv.Perm (Fin n), ∏ t : Fin n,
    (1 - (2 : ℂ) • P : Matrix (Fin d) (Fin d) ℂ) (u.1 t) (u.2 (σ t))) /
      probeNormalization d n

theorem projectorAmplitude_measurable {d n : ℕ} (u : ProbeIndex d n) :
    Measurable (fun P : Matrix (Fin d) (Fin d) ℂ => projectorAmplitude P u) := by
  classical
  unfold projectorAmplitude
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro σ _
  apply Finset.measurable_prod
  intro t _
  exact measurable_const.sub (measurable_const.mul
    ((measurable_pi_apply (u.2 (σ t))).comp (measurable_pi_apply (u.1 t))))

theorem sphereAmplitude_projector {d n : ℕ} (v : Sphere d) (u : ProbeIndex d n) :
    sphereAmplitude v u = projectorAmplitude (directionProjector v) u := by
  have hr : radiusSquared (WithLp.ofLp (v : Euc d)) = 1 := by
    rw [← norm_sq_eq_radius]
    change ‖(v : Euc d)‖ ^ 2 = 1
    rw [mem_sphere_zero_iff_norm.mp v.property, one_pow]
  unfold sphereAmplitude amplitude projectorAmplitude
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.prod_congr rfl
  intro t _
  simp [reflection, hr, directionProjector, Matrix.one_apply, Matrix.vecMulVec_apply, mul_assoc]

theorem density_eq_projective_covariance (d n : ℕ) [Nontrivial (Euc d)] (fallback : Sphere d) :
    density d n = covariance (projectiveProbability d) (projectorAmplitude (n := n)) := by
  rw [density_eq_sphere_covariance d n fallback, projectiveProbability,
    covariance_map _ _ directionProjector_measurable _ projectorAmplitude_measurable]
  congr 1
  funext x i
  exact sphereAmplitude_projector x i

theorem density_trace {d n : ℕ} (hd : 0 < d) : Matrix.trace (density d n) = 1 := by
  have : Nonempty (Fin d × Fin 2) := ⟨⟨⟨0,hd⟩,0⟩⟩
  exact ReflectionEntropy.frozen_density_trace d n hd

/-- Sphere points give Hermitian rank-one projectors of trace one. -/
theorem directionProjector_properties {d : ℕ} (v : Sphere d) :
    (directionProjector v).PosSemidef ∧
      Matrix.trace (directionProjector v) = 1 ∧
      directionProjector v * directionProjector v = directionProjector v := by
  let c := coordinate (WithLp.ofLp (v : Euc d))
  have hr : radiusSquared (WithLp.ofLp (v : Euc d)) = 1 := by
    rw [← norm_sq_eq_radius]
    change ‖(v : Euc d)‖ ^ 2 = 1
    rw [mem_sphere_zero_iff_norm.mp v.property, one_pow]
  have hin : star c ⬝ᵥ c = 1 := by
    unfold dotProduct
    change (∑ i : Fin d, star (c i) * c i) = 1
    have he (i : Fin d) : star (c i) * c i =
        (((WithLp.ofLp (v : Euc d)) (i,0))^2 +
          ((WithLp.ofLp (v : Euc d)) (i,1))^2 : ℝ) := by
      change (starRingEnd ℂ) (c i) * c i = _
      rw [← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm]
      exact_mod_cast norm_coordinate_sq (WithLp.ofLp (v : Euc d)) i
    simp only [he, ← Complex.ofReal_sum]
    change (radiusSquared (WithLp.ofLp (v : Euc d)) : ℂ) = 1
    rw [hr, Complex.ofReal_one]
  change (Matrix.vecMulVec c (star c)).PosSemidef ∧ _ ∧ _
  refine ⟨Matrix.posSemidef_vecMulVec_self_star c, ?_, ?_⟩
  · change Matrix.trace (Matrix.vecMulVec c (star c)) = 1
    rw [Matrix.trace_vecMulVec, dotProduct_comm, hin]
  · change Matrix.vecMulVec c (star c) * Matrix.vecMulVec c (star c) =
      Matrix.vecMulVec c (star c)
    rw [Matrix.vecMulVec_mul_vecMulVec, hin, one_smul]

theorem projectiveProbability_isProbability {d : ℕ} [Nontrivial (Euc d)] (fallback : Sphere d) :
    IsProbabilityMeasure (projectiveProbability d) := by
  rw [← frozenProjective_map fallback]
  exact (Measure.isProbabilityMeasure_map_iff
    (directionProjector_measurable.comp (frozenDirection_measurable fallback)).aemeasurable).mpr
      inferInstance


end ReflectionMeasure
