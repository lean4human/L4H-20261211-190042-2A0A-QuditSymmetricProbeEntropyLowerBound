import Covariance

open MeasureTheory Matrix
open scoped BigOperators ComplexOrder

namespace ReflectionMeasure

abbrev Word (d n : ℕ) := Fin n → Fin d
abbrev ProbeIndex (d n : ℕ) := Word d n × Word d n

def dimension (d n : ℕ) : ℕ := Nat.choose (n+d-1) (d-1)

def coordinate {d : ℕ} (x : Coordinates d) (i : Fin d) : ℂ :=
  Complex.mk (x (i,0)) (x (i,1))

noncomputable def reflection {d : ℕ} (x : Coordinates d) (i j : Fin d) : ℂ :=
  (if i=j then 1 else 0) - 2 * coordinate x i * star (coordinate x j) / (radiusSquared x : ℂ)

noncomputable def probeNormalization (d n : ℕ) : ℂ :=
  (Nat.factorial n : ℂ) * (Real.sqrt (dimension d n : ℝ) : ℂ)

noncomputable def amplitude {d n : ℕ} (x : Coordinates d) (u : ProbeIndex d n) : ℂ :=
  (∑ σ : Equiv.Perm (Fin n), ∏ t : Fin n, reflection x (u.1 t) (u.2 (σ t))) /
    probeNormalization d n

noncomputable def density (d n : ℕ) : Matrix (ProbeIndex d n) (ProbeIndex d n) ℂ :=
  fun u v => (∫ x, amplitude x u * star (amplitude x v) ∂restrictedVolume d) /
    (ballVolume d : ℂ)

theorem density_eq_covariance (d n : ℕ) :
    density d n = covariance (ballProbability d) (amplitude (n := n)) := by
  ext u v
  exact (normalized_integral d _).symm

theorem coordinate_continuous {d : ℕ} (i : Fin d) :
    Continuous (fun x : Coordinates d => coordinate x i) := by
  have he : (fun x : Coordinates d => coordinate x i) =
      fun x => (x (i,0) : ℂ) + (x (i,1) : ℂ) * Complex.I := by
    funext x
    apply Complex.ext <;> simp [coordinate]
  rw [he]
  fun_prop

theorem radiusSquared_continuous (d : ℕ) :
    Continuous (radiusSquared (d := d)) := by
  unfold radiusSquared
  fun_prop

theorem reflection_measurable {d : ℕ} (i j : Fin d) :
    Measurable (fun x : Coordinates d => reflection x i j) := by
  unfold reflection
  have hi := (coordinate_continuous i).measurable
  have hj := Complex.continuous_conj.measurable.comp (coordinate_continuous j).measurable
  have hr := Complex.continuous_ofReal.measurable.comp (radiusSquared_continuous d).measurable
  exact measurable_const.sub ((measurable_const.mul hi).mul hj |>.div hr)

theorem amplitude_measurable {d n : ℕ} (u : ProbeIndex d n) :
    Measurable (fun x : Coordinates d => amplitude x u) := by
  classical
  unfold amplitude
  exact (Finset.measurable_sum _ (fun σ _ => Finset.measurable_prod _ (fun t _ =>
    reflection_measurable (u.1 t) (u.2 (σ t))))).div_const _

theorem norm_coordinate_sq {d : ℕ} (x : Coordinates d) (i : Fin d) :
    ‖coordinate x i‖^2 = x (i,0)^2 + x (i,1)^2 := by
  rw [Complex.sq_norm]
  simp [coordinate, Complex.normSq_apply, pow_two]

theorem radiusSquared_nonneg {d : ℕ} (x : Coordinates d) : 0 ≤ radiusSquared x := by
  unfold radiusSquared
  positivity

theorem norm_reflection_le {d : ℕ} (x : Coordinates d) (i j : Fin d) :
    ‖reflection x i j‖ ≤ 3 := by
  have hb (k : Fin d) : ‖coordinate x k‖^2 ≤ radiusSquared x := by
    rw [norm_coordinate_sq]
    exact Finset.single_le_sum (f := fun l => x (l,0)^2 + x (l,1)^2)
      (fun _ _ => by positivity) (Finset.mem_univ k)
  have hprod : ‖coordinate x i‖ * ‖coordinate x j‖ ≤ radiusSquared x := by
    nlinarith [hb i, hb j, sq_nonneg (‖coordinate x i‖-‖coordinate x j‖)]
  have hr : ‖(radiusSquared x : ℂ)‖ = radiusSquared x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (radiusSquared_nonneg x)]
  have hdiv : ‖(2:ℂ) * coordinate x i * star (coordinate x j) / (radiusSquared x : ℂ)‖ ≤ 2 := by
    rw [norm_div, norm_mul, norm_mul, norm_star, hr]
    have htwo : ‖(2:ℂ)‖=2 := by norm_num
    rw [htwo]
    rcases (radiusSquared_nonneg x).eq_or_lt with h|h
    · simp [← h]
    · apply (div_le_iff₀ h).2
      linarith
  have hdiag : ‖(if i=j then 1 else 0 : ℂ)‖ ≤ 1 := by split <;> simp
  exact (norm_sub_le _ _).trans (by linarith)

theorem amplitude_bounded {d n : ℕ} (x : Coordinates d) (u : ProbeIndex d n) :
    ‖amplitude x u‖ ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * 3^n / ‖probeNormalization d n‖ := by
  classical
  unfold amplitude
  rw [norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (3:ℝ)^n := by
      apply Finset.sum_le_sum
      intro σ _
      rw [norm_prod]
      calc
        _ ≤ ∏ _ : Fin n, (3 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => norm_reflection_le x _ _)
        _ = _ := by simp
    _ = _ := by simp

theorem density_psd (d n : ℕ) : (density d n).PosSemidef := by
  rw [density_eq_covariance]
  apply covariance_psd
  intro i j
  let B := (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * 3^n / ‖probeNormalization d n‖
  refine (integrable_const (B*B)).mono'
    (((amplitude_measurable i).mul (Complex.continuous_conj.measurable.comp
      (amplitude_measurable j))).aestronglyMeasurable) ?_
  apply Filter.Eventually.of_forall
  intro x
  rw [norm_mul, norm_star]
  exact mul_le_mul (amplitude_bounded x i) (amplitude_bounded x j) (norm_nonneg _) (by positivity)

theorem density_trace_of_unit (d n : ℕ)
    (hnorm : ∀ᵐ x ∂ballProbability d, ∑ i : ProbeIndex d n, Complex.normSq (amplitude x i) = 1) :
    Matrix.trace (density d n)=1 := by
  rw [density_eq_covariance]
  exact (covariance_of_unit _ _ amplitude_measurable hnorm).2

theorem density_spectrum (d n : ℕ) [DecidableEq (ProbeIndex d n)] :
    ∃ eigenvalue : ProbeIndex d n → ℝ, (∀ i, 0 ≤ eigenvalue i) ∧
      (density d n).charpoly = ∏ i, (Polynomial.X - Polynomial.C (eigenvalue i : ℂ)) := by
  exact ⟨(density_psd d n).isHermitian.eigenvalues, (density_psd d n).eigenvalues_nonneg,
    (density_psd d n).isHermitian.charpoly_eq⟩


end ReflectionMeasure
