import UnitaryProbe

open Matrix MeasureTheory
open scoped BigOperators ComplexOrder Kronecker

namespace ReflectionMeasure

/-- Finite-dimensional covariance respects linear transformations of the probe.
    Entrywise integrability suffices to commute the finite sums with integration. -/
theorem covariance_mulVec {X I : Type*} [MeasurableSpace X] [Fintype I]
    (μ : Measure X) (ψ : X → I → ℂ) (W : Matrix I I ℂ)
    (hint : ∀ i j, Integrable (fun x => ψ x i * star (ψ x j)) μ) :
    covariance μ (fun x => W *ᵥ ψ x) = W * covariance μ ψ * Wᴴ := by
  ext i j
  let f (b a : I) (x : X) : ℂ := W i a * (ψ x a * star (ψ x b)) * star (W j b)
  have hf (b a : I) : Integrable (f b a) μ := ((hint a b).const_mul _).mul_const _
  have he (x : X) : (W *ᵥ ψ x) i * star ((W *ᵥ ψ x) j) = ∑ b, ∑ a, f b a x := by
    have hh := congrArg (fun M : Matrix I I ℂ => M i j) (outer_mulVec W (ψ x))
    change (W *ᵥ ψ x) i * star ((W *ᵥ ψ x) j) = (W * Matrix.vecMulVec (ψ x) (star (ψ x)) * Wᴴ) i j at hh
    rw [hh]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Finset.sum_mul, f]
  change (∫ x, (W *ᵥ ψ x) i * star ((W *ᵥ ψ x) j) ∂μ) =
    (W * covariance μ ψ * Wᴴ) i j
  simp_rw [he]
  rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ (fun a _ => hf b a))]
  simp_rw [integral_finsetSum _ (fun a _ => hf _ a)]
  simp only [f, integral_mul_const, integral_const_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul, covariance]

/-- The exact word-indexed density is invariant under tensor-power conjugation. -/
theorem density_invariant {d : ℕ} (n : ℕ) (hd : 0 < d) (U : SmallMat d)
    (hU : Uᴴ * U=1) (hU' : U * Uᴴ=1) :
    probeAction n U * density d n * (probeAction n U)ᴴ = density d n := by
  let μ := ballProbability d
  let ψ := amplitude (d := d) (n := n)
  let W := probeAction n U
  let F := coordinateTransport U hU hU'
  have : Nonempty (Fin d × Fin 2) := ⟨⟨⟨0,hd⟩,0⟩⟩
  have hnorm : ∀ᵐ x ∂μ, ∑ i, Complex.normSq (ψ x i) = 1 := by
    filter_upwards [ballProbability_ae_ne_zero d] with x hx
    exact ReflectionEntropy.frozen_amplitude_unit hd hx
  have hint := covariance_integrable_of_unit μ ψ amplitude_measurable hnorm
  change W * density d n * Wᴴ = density d n
  rw [density_eq_covariance]
  change W * covariance μ ψ * Wᴴ = covariance μ ψ
  calc
    _ = covariance μ (fun x => W *ᵥ ψ x) := (covariance_mulVec μ ψ W hint).symm
    _ = covariance μ (ψ ∘ F) := by
      congr 1
      funext x
      exact (amplitude_transport U hU hU' x).symm
    _ = covariance (Measure.map F μ) ψ := by
      exact (covariance_map μ F (coordinateTransport_preserves_ball U hU hU').measurable
        ψ amplitude_measurable).symm
    _ = _ := by rw [(coordinateTransport_preserves_ball U hU hU').map_eq]

theorem density_commute {d : ℕ} (n : ℕ) (hd : 0 < d) (U : SmallMat d)
    (hU : Uᴴ * U=1) (hU' : U * Uᴴ=1) :
    Commute (density d n) (probeAction n U) := by
  show density d n * probeAction n U = probeAction n U * density d n
  calc
    _ = (probeAction n U * density d n * (probeAction n U)ᴴ) * probeAction n U :=
      congrArg (fun M => M * probeAction n U) (density_invariant n hd U hU hU').symm
    _ = _ := by
      rw [Matrix.mul_assoc (probeAction n U * density d n), probeAction_adjoint_mul n U hU,
        Matrix.mul_one]

theorem density_commute_unitary {d : ℕ} (n : ℕ) (hd : 0 < d)
    (U : unitary (SmallMat d)) :
    Commute (density d n)
      (probeRepresentation d n U : Matrix (ProbeIndex d n) (ProbeIndex d n) ℂ) :=
  density_commute n hd U (Unitary.star_mul_self_of_mem U.property)
    (Unitary.mul_star_self_of_mem U.property)


end ReflectionMeasure
