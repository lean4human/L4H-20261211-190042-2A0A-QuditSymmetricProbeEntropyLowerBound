import Mathlib
open MeasureTheory Set Metric
open scoped BigOperators ENNReal

namespace ReflectionMeasure

abbrev Coordinates (d : ℕ) := Fin d × Fin 2 → ℝ
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d × Fin 2)

def radiusSquared {d : ℕ} (x : Coordinates d) : ℝ :=
  ∑ i : Fin d, (x (i,0)^2 + x (i,1)^2)

noncomputable def restrictedVolume (d : ℕ) : Measure (Coordinates d) :=
  volume.restrict {x | radiusSquared x < 1}

noncomputable def ballVolume (d : ℕ) : ℝ := (restrictedVolume d Set.univ).toReal

noncomputable def ballProbability (d : ℕ) : Measure (Coordinates d) :=
  (restrictedVolume d Set.univ)⁻¹ • restrictedVolume d

theorem norm_sq_eq_radius {d : ℕ} (x : Coordinates d) :
    ‖(WithLp.toLp 2 x : Euc d)‖^2 = radiusSquared x := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  simp [radiusSquared, Fin.sum_univ_two]

theorem ball_preimage (d : ℕ) :
    {x : Coordinates d | radiusSquared x < 1} =
      (WithLp.toLp 2) ⁻¹' (ball (0 : Euc d) 1) := by
  ext x
  change radiusSquared x < 1 ↔ _
  rw [Set.mem_preimage, mem_ball_zero_iff, ← norm_sq_eq_radius]
  constructor
  · intro h
    nlinarith [norm_nonneg (WithLp.toLp 2 x : Euc d)]
  · intro h
    nlinarith [norm_nonneg (WithLp.toLp 2 x : Euc d)]

theorem restrictedVolume_univ (d : ℕ) :
    restrictedVolume d Set.univ = volume (ball (0 : Euc d) 1) := by
  rw [restrictedVolume, Measure.restrict_apply_univ, ball_preimage]
  exact (PiLp.volume_preserving_toLp (Fin d × Fin 2)).measure_preimage (measurableSet_ball (x := (0 : Euc d)) (ε := 1)).nullMeasurableSet

theorem restrictedVolume_ne_zero (d : ℕ) : restrictedVolume d Set.univ ≠ 0 := by
  rw [restrictedVolume_univ]
  exact (measure_ball_pos volume _ zero_lt_one).ne'

theorem restrictedVolume_ne_top (d : ℕ) : restrictedVolume d Set.univ ≠ ∞ := by
  rw [restrictedVolume_univ]
  exact measure_ball_lt_top.ne

instance (d : ℕ) : IsFiniteMeasure (restrictedVolume d) :=
  ⟨lt_top_iff_ne_top.mpr (restrictedVolume_ne_top d)⟩

theorem ballVolume_pos (d : ℕ) : 0 < ballVolume d :=
  ENNReal.toReal_pos (restrictedVolume_ne_zero d) (restrictedVolume_ne_top d)

instance (d : ℕ) : IsProbabilityMeasure (ballProbability d) := by
  constructor
  rw [ballProbability, Measure.smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel (restrictedVolume_ne_zero d) (restrictedVolume_ne_top d)]

theorem normalized_integral (d : ℕ) (f : Coordinates d → ℂ) :
    ∫ x, f x ∂ballProbability d =
      (∫ x, f x ∂restrictedVolume d) / (ballVolume d : ℂ) := by
  rw [ballProbability, integral_smul_measure, ENNReal.toReal_inv]
  simp [Complex.real_smul, ballVolume, div_eq_mul_inv, mul_comm]


end ReflectionMeasure
