import BallMeasure

open MeasureTheory Matrix
open scoped BigOperators ComplexOrder

namespace ReflectionMeasure

section Covariance

variable {X I : Type*} [MeasurableSpace X] [Fintype I]

noncomputable def covariance (μ : Measure X) (ψ : X → I → ℂ) : Matrix I I ℂ :=
  fun i j => ∫ x, ψ x i * star (ψ x j) ∂μ

theorem covariance_psd (μ : Measure X) (ψ : X → I → ℂ)
    (hint : ∀ i j, Integrable (fun x => ψ x i * star (ψ x j)) μ) :
    (covariance μ ψ).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    change star (∫ x, ψ x j * star (ψ x i) ∂μ) = _
    change (starRingEnd ℂ) (∫ x, ψ x j * star (ψ x i) ∂μ) =
      ∫ x, ψ x i * star (ψ x j) ∂μ
    rw [← integral_conj]
    simp [mul_comm]
  · intro v
    let f (i j : I) (x : X) := star (v i) * (ψ x i * star (ψ x j)) * v j
    have hf (i j : I) : Integrable (f i j) μ :=
      ((hint i j).const_mul _).mul_const _
    have he : star v ⬝ᵥ (covariance μ ψ *ᵥ v) = ∫ x, ∑ i, ∑ j, f i j x ∂μ := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hf i j))]
      simp_rw [integral_finsetSum _ (fun j _ => hf _ j)]
      simp only [dotProduct, Matrix.mulVec, f, covariance, integral_mul_const,
        integral_const_mul, Finset.mul_sum, Pi.star_apply]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ac_rfl
    rw [he]
    apply integral_nonneg
    intro x
    have h := (Matrix.posSemidef_vecMulVec_self_star (ψ x)).dotProduct_mulVec_nonneg v
    simpa [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, f, Finset.mul_sum, mul_assoc] using h

theorem covariance_trace (μ : Measure X) (ψ : X → I → ℂ)
    (hint : ∀ i, Integrable (fun x => ψ x i * star (ψ x i)) μ) :
    Matrix.trace (covariance μ ψ) = ∫ x, ∑ i, ψ x i * star (ψ x i) ∂μ := by
  unfold Matrix.trace covariance
  exact (integral_finsetSum _ (fun i _ => hint i)).symm

theorem covariance_integrable_of_unit (μ : Measure X) [IsFiniteMeasure μ]
    (ψ : X → I → ℂ) (hmeas : ∀ i, Measurable (fun x => ψ x i))
    (hnorm : ∀ᵐ x ∂μ, ∑ i, Complex.normSq (ψ x i) = 1) (i j : I) :
    Integrable (fun x => ψ x i * star (ψ x j)) μ := by
  classical
  refine (integrable_const (1:ℝ)).mono'
    (((hmeas i).mul (Complex.continuous_conj.measurable.comp (hmeas j))).aestronglyMeasurable) ?_
  filter_upwards [hnorm] with x hx
  have hbound (k : I) : ‖ψ x k‖ ≤ 1 := by
    have hs : Complex.normSq (ψ x k) ≤ 1 := hx ▸
      Finset.single_le_sum (f := fun l => Complex.normSq (ψ x l))
        (fun l _ => Complex.normSq_nonneg _) (Finset.mem_univ k)
    rw [← Complex.sq_norm] at hs
    nlinarith [norm_nonneg (ψ x k)]
  rw [norm_mul, norm_star]
  calc
    _ ≤ 1 * ‖ψ x j‖ := mul_le_mul_of_nonneg_right (hbound i) (norm_nonneg _)
    _ ≤ 1 := by rw [one_mul]; exact hbound j

theorem covariance_of_unit (μ : Measure X) [IsProbabilityMeasure μ]
    (ψ : X → I → ℂ) (hmeas : ∀ i, Measurable (fun x => ψ x i))
    (hnorm : ∀ᵐ x ∂μ, ∑ i, Complex.normSq (ψ x i) = 1) :
    (covariance μ ψ).PosSemidef ∧ Matrix.trace (covariance μ ψ) = 1 := by
  have hi := covariance_integrable_of_unit μ ψ hmeas hnorm
  refine ⟨covariance_psd μ ψ hi, ?_⟩
  rw [covariance_trace μ ψ (fun i => hi i i)]
  have he : (fun x => ∑ i, ψ x i * star (ψ x i)) =ᵐ[μ] fun _ => (1:ℂ) := by
    filter_upwards [hnorm] with x hx
    change (∑ i, ψ x i * (starRingEnd ℂ) (ψ x i)) = (1 : ℂ)
    simp only [Complex.mul_conj]
    exact_mod_cast hx
  rw [integral_congr_ae he]
  simp

omit [Fintype I] in
theorem covariance_map {Y : Type*} [MeasurableSpace Y]
    (μ : Measure X) (f : X → Y) (hf : Measurable f)
    (ψ : Y → I → ℂ) (hψ : ∀ i, Measurable (fun y => ψ y i)) :
    covariance (Measure.map f μ) ψ = covariance μ (ψ ∘ f) := by
  ext i j
  exact integral_map hf.aemeasurable ((hψ i).mul (Complex.continuous_conj.measurable.comp (hψ j))).aestronglyMeasurable

end Covariance


end ReflectionMeasure
