import ReflectionOrbit

open Matrix MeasureTheory
open scoped InnerProductSpace

namespace ReflectionEntropy

open ReflectionMeasure

/-- Compressing a covariance by a rectangular matrix acts on each probe before averaging. -/
theorem covariance_rectangular {X I J : Type*} [MeasurableSpace X] [Fintype I] [Fintype J]
    (μ : Measure X) (ψ : X → I → ℂ) (L : Matrix J I ℂ)
    (hint : ∀ i j, Integrable (fun x => ψ x i * star (ψ x j)) μ) :
    covariance μ (fun x => L *ᵥ ψ x) = L * covariance μ ψ * Lᴴ := by
  ext i j
  let f (a b : I) (x : X) : ℂ := L i a * (ψ x a * star (ψ x b)) * star (L j b)
  have hf (a b : I) : Integrable (f a b) μ := ((hint a b).const_mul _).mul_const _
  have he (x : X) :
      (L *ᵥ ψ x) i * star ((L *ᵥ ψ x) j) = ∑ b, ∑ a, f a b x := by
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    unfold f
    ring
  change (∫ x, (L *ᵥ ψ x) i * star ((L *ᵥ ψ x) j) ∂μ) =
    (L * covariance μ ψ * Lᴴ) i j
  simp_rw [he]
  rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ (fun a _ => hf a b))]
  simp_rw [integral_finsetSum _ (fun a _ => hf a _)]
  simp only [f, integral_mul_const, integral_const_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul, covariance]

theorem frozen_amplitude_products_integrable {d n : ℕ} (hd : 0 < d)
    (i j : ProbeIndex d n) :
    Integrable (fun x => amplitude x i * star (amplitude x j)) (ballProbability d) := by
  have : Nonempty (Fin d × Fin 2) := ⟨⟨⟨0, hd⟩, 0⟩⟩
  apply covariance_integrable_of_unit _ _ amplitude_measurable
  filter_upwards [ballProbability_ae_ne_zero d] with x hx
  exact frozen_amplitude_unit hd hx

theorem compressedDensity_eq_ball_covariance (d n : ℕ) (hd : 0 < d) :
    compressedDensity d n = covariance (ballProbability d) (compressedAmplitude n) := by
  unfold compressedDensity compressedAmplitude
  rw [density_eq_covariance, covariance_rectangular _ _ _ (frozen_amplitude_products_integrable hd),
    conjTranspose_conjTranspose]

theorem compressedAmplitude_products_integrable {d n : ℕ} (hd : 0 < d)
    (i j : OccupationPair d n) :
    Integrable (fun x => compressedAmplitude n x i * star (compressedAmplitude n x j))
      (ballProbability d) := by
  let L := (pairedEmbedding d n)ᴴ
  let ψ := amplitude (d := d) (n := n)
  let f (a b : ProbeIndex d n) (x : Coordinates d) :=
    L i a * (ψ x a * star (ψ x b)) * star (L j b)
  have hi (a b : ProbeIndex d n) : Integrable (f a b) (ballProbability d) :=
    ((frozen_amplitude_products_integrable hd a b).const_mul _).mul_const _
  have hh (x : Coordinates d) :
      compressedAmplitude n x i * star (compressedAmplitude n x j) = ∑ a, ∑ b, f a b x := by
    change (L *ᵥ ψ x) i * star ((L *ᵥ ψ x) j) = _
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    unfold f
    ring
  simp_rw [hh]
  exact integrable_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hi a b))

noncomputable def compressedProbe {d : ℕ} (n : ℕ) (x : Coordinates d) :
    EuclideanSpace ℂ (OccupationPair d n) := WithLp.toLp 2 (compressedAmplitude n x)

theorem compressedProbe_in_orbit {d n : ℕ} (i : Fin d) {x : Coordinates d} (hx : x ≠ 0) :
    ∃ U : unitary (SmallMat d),
      compressedProbe n x = compressedIsometry d n U (compressedProbe n (referenceCoordinates i)) := by
  obtain ⟨U, hU⟩ := compressedAmplitude_in_orbit (n := n) i hx
  refine ⟨U, ?_⟩
  unfold compressedProbe
  rw [compressedIsometry_apply, hU]

/-- The finite-dimensional expectation of a covariance is the integral of squared overlaps. -/
theorem covariance_expectation {X I : Type*} [MeasurableSpace X] [Fintype I] [DecidableEq I]
    (μ : Measure X) (ψ : X → I → ℂ)
    (hint : ∀ i j, Integrable (fun x => ψ x i * star (ψ x j)) μ)
    (v : EuclideanSpace ℂ I) :
    (⟪v, (covariance μ ψ).toEuclideanLin v⟫_ℂ =
      ∫ x, ((‖⟪v, (WithLp.toLp 2 (ψ x) : EuclideanSpace ℂ I)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) ∂μ) ∧
    Integrable (fun x => ((‖⟪v, (WithLp.toLp 2 (ψ x) : EuclideanSpace ℂ I)⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) μ := by
  let f (a b : I) (x : X) := star (v.ofLp a) * (ψ x a * star (ψ x b)) * v.ofLp b
  have hf (a b : I) : Integrable (f a b) μ := ((hint a b).const_mul _).mul_const _
  have he (x : X) :
      ((‖⟪v, (WithLp.toLp 2 (ψ x) : EuclideanSpace ℂ I)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) =
        ∑ a, ∑ b, f a b x := by
    rw [Complex.sq_norm, ← Complex.mul_conj, EuclideanSpace.inner_eq_star_dotProduct]
    change (ψ x ⬝ᵥ star v.ofLp) * star (ψ x ⬝ᵥ star v.ofLp) = _
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    unfold f
    ring
  constructor
  · simp_rw [he]
    rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hf a b))]
    simp_rw [integral_finsetSum _ (fun b _ => hf _ b)]
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, dotProduct_comm]
    change star v.ofLp ⬝ᵥ ((covariance μ ψ) *ᵥ v.ofLp) = _
    simp only [f, integral_mul_const, integral_const_mul, dotProduct, Matrix.mulVec,
      Finset.mul_sum, Pi.star_apply]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    unfold covariance
    ring
  · simp_rw [he]
    exact integrable_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hf a b))


end ReflectionEntropy
