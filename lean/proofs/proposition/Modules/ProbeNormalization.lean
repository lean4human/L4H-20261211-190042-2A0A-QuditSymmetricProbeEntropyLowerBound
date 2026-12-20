import OccupationOrbits
import SphereCovariance

open Matrix MeasureTheory
open scoped BigOperators ComplexOrder

namespace ReflectionEntropy

private theorem reflection_radius_pos {d : ℕ} {x : ReflectionMeasure.Coordinates d}
    (hx : x ≠ 0) : 0 < ReflectionMeasure.radiusSquared x := by
  rw [← ReflectionMeasure.norm_sq_eq_radius]
  have hxe : (WithLp.toLp 2 x : ReflectionMeasure.Euc d) ≠ 0 := by
    intro h
    apply hx
    exact congrArg (WithLp.ofLp (p:=2)) h
  exact pow_pos (norm_pos_iff.mpr hxe) 2

theorem reflection_isometry {d : ℕ} {x : ReflectionMeasure.Coordinates d} (hx : x ≠ 0) :
    let R : Matrix (Fin d) (Fin d) ℂ := ReflectionMeasure.reflection x
    Rᴴ * R = 1 := by
  classical
  let R : Matrix (Fin d) (Fin d) ℂ := ReflectionMeasure.reflection x
  change Rᴴ * R = 1
  let c : Matrix (Fin d) Unit ℂ := fun i _ => ReflectionMeasure.coordinate x i
  let radius := ReflectionMeasure.radiusSquared x
  let factor : ℂ := 2 / (radius : ℂ)
  have hr : (radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (reflection_radius_pos hx))
  have hfactor : star factor = factor := by simp [factor]
  have hsum : (cᴴ * c : Matrix Unit Unit ℂ) = (radius : ℂ) • 1 := by
    ext i j
    cases i
    cases j
    change (∑ i : Fin d, star (ReflectionMeasure.coordinate x i) *
      ReflectionMeasure.coordinate x i) = _
    have hcoord (i : Fin d) : star (ReflectionMeasure.coordinate x i) *
        ReflectionMeasure.coordinate x i = ((x (i,0)^2+x (i,1)^2 : ℝ) : ℂ) := by
      change (starRingEnd ℂ) (ReflectionMeasure.coordinate x i) *
        ReflectionMeasure.coordinate x i = _
      rw [← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm,
        ReflectionMeasure.norm_coordinate_sq]
    simp only [hcoord, ← Complex.ofReal_sum, ReflectionMeasure.radiusSquared, radius,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  let G : Matrix (Fin d) (Fin d) ℂ := c * cᴴ
  have hG : Gᴴ = G := by simp [G]
  have hG2 : G * G = (radius : ℂ) • G := by
    change (c*cᴴ)*(c*cᴴ) = _
    calc
      _ = (c*(cᴴ*c))*cᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hsum, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hG_entry (i j : Fin d) :
      G i j = ReflectionMeasure.coordinate x i * star (ReflectionMeasure.coordinate x j) := by
    change ∑ u : Unit, c i u * star (c j u) = _
    simp [c]
  have hR : R = 1 - factor • G := by
    ext i j
    simp [R, ReflectionMeasure.reflection, Matrix.one_apply, factor, radius, hG_entry]
    ring
  have hscalar : factor * factor * (radius : ℂ) = factor + factor := by
    dsimp only [factor]
    field_simp
    ring
  rw [hR, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
    hfactor, hG]
  have hsq : (factor • G : Matrix (Fin d) (Fin d) ℂ) * (factor • G) =
      (factor * factor * (radius : ℂ)) • G := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hG2, smul_smul, smul_smul, mul_assoc]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hsq, hscalar,
    add_smul]
  abel

theorem frozen_amplitude_eq {d n : ℕ} (x : ReflectionMeasure.Coordinates d)
    (u : ReflectionMeasure.ProbeIndex d n) :
    ReflectionMeasure.amplitude x u =
      (tensorWords n (ReflectionMeasure.reflection x) * symmetrizer d n) u.1 u.2 /
        (Real.sqrt (ReflectionMeasure.dimension d n : ℝ) : ℂ) := by
  rw [tensor_mul_symmetrizer_apply (show Matrix (Fin d) (Fin d) ℂ from ReflectionMeasure.reflection x),
    ReflectionMeasure.amplitude,
    ReflectionMeasure.probeNormalization, div_div]

theorem frozen_amplitude_unit {d n : ℕ} (hd : 0 < d)
    {x : ReflectionMeasure.Coordinates d} (hx : x ≠ 0) :
    (∑ u : ReflectionMeasure.ProbeIndex d n,
      Complex.normSq (ReflectionMeasure.amplitude x u)) = 1 := by
  classical
  let R : Matrix (Fin d) (Fin d) ℂ := ReflectionMeasure.reflection x
  let B : Matrix (Word d n) (Word d n) ℂ := tensorWords n R * symmetrizer d n
  have ht : (Bᴴ * B).trace = (ReflectionMeasure.dimension d n : ℂ) := by
    dsimp only [B]
    rw [tensor_unitary_symm_gram R (reflection_isometry hx), symmetrizer_trace hd]
    rfl
  have ht' : (∑ u : ReflectionMeasure.ProbeIndex d n, Complex.normSq (B u.1 u.2)) =
      (ReflectionMeasure.dimension d n : ℝ) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.ofReal_natCast] using ht
  have hdpos : 0 < ReflectionMeasure.dimension d n := by
    unfold ReflectionMeasure.dimension
    apply Nat.choose_pos
    omega
  have hs : Complex.normSq ((Real.sqrt (ReflectionMeasure.dimension d n : ℝ) : ℝ) : ℂ) =
      (ReflectionMeasure.dimension d n : ℝ) := by
    rw [← Complex.sq_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  simp_rw [frozen_amplitude_eq, Complex.normSq_div, hs]
  change (∑ u : ReflectionMeasure.ProbeIndex d n, Complex.normSq (B u.1 u.2) /
    (ReflectionMeasure.dimension d n : ℝ)) = 1
  rw [← Finset.sum_div, ht', div_self (by exact_mod_cast Nat.ne_of_gt hdpos)]

theorem frozen_density_trace (d n : ℕ) (hd : 0 < d) [Nontrivial (ReflectionMeasure.Euc d)] :
    (ReflectionMeasure.density d n).trace = 1 := by
  apply ReflectionMeasure.density_trace_of_unit
  filter_upwards [ReflectionMeasure.ballProbability_ae_ne_zero d] with x hx
  exact frozen_amplitude_unit hd hx


end ReflectionEntropy
