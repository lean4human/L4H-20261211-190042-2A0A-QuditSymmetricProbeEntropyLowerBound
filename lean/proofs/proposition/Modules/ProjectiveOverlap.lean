import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped InnerProductSpace

namespace ReflectionEntropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem inner_linearCombinations_eq {ι : Type*} {v w : ι → E}
    (h : ∀ i j, ⟪v i, v j⟫_ℂ = ⟪w i, w j⟫_ℂ) (x y : ι →₀ ℂ) :
    ⟪Finsupp.linearCombination ℂ v x, Finsupp.linearCombination ℂ v y⟫_ℂ =
      ⟪Finsupp.linearCombination ℂ w x, Finsupp.linearCombination ℂ w y⟫_ℂ := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum_inner, Finsupp.inner_sum,
    inner_smul_left, inner_smul_right, h]

/-- Two families with identical Gram matrices are carried to each other by a linear isometry. -/
theorem exists_isometry_of_gram_eq [FiniteDimensional ℂ E] {ι : Type*} {v w : ι → E}
    (h : ∀ i j, ⟪v i, v j⟫_ℂ = ⟪w i, w j⟫_ℂ) :
    ∃ U : E ≃ₗᵢ[ℂ] E, ∀ i, U (v i) = w i := by
  let f := Finsupp.linearCombination ℂ v
  let g := Finsupp.linearCombination ℂ w
  have hinner (x y : ι →₀ ℂ) : ⟪f x, f y⟫_ℂ = ⟪g x, g y⟫_ℂ :=
    inner_linearCombinations_eq h x y
  have hker : LinearMap.ker f.rangeRestrict ≤ LinearMap.ker g := by
    intro x hx
    have hf : f x = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hx)
    apply LinearMap.mem_ker.2
    have hh := hinner x x
    rw [hf, inner_zero_left] at hh
    exact inner_self_eq_zero.1 hh.symm
  have hsurj : Function.Surjective f.rangeRestrict := fun y => by
    obtain ⟨x, hx⟩ := y.2
    exact ⟨x, Subtype.ext hx⟩
  let L := (f.rangeRestrict.liftOfSurjective hsurj) ⟨g, hker⟩
  have hL (x : ι →₀ ℂ) : L (f.rangeRestrict x) = g x :=
    LinearMap.equivOfSurjective_apply hsurj hker
  have hLinner (x y : LinearMap.range f) : ⟪L x, L y⟫_ℂ = ⟪x, y⟫_ℂ := by
    obtain ⟨x, rfl⟩ := hsurj x
    obtain ⟨y, rfl⟩ := hsurj y
    rw [hL, hL]
    exact (hinner x y).symm
  let I := L.isometryOfInner hLinner
  let T := I.extend
  let U := LinearIsometryEquiv.ofSurjective T
    (LinearMap.surjective_of_injective (f := T.toLinearMap) T.injective)
  refine ⟨U, fun i => ?_⟩
  let c : ι →₀ ℂ := Finsupp.single i 1
  have hv : f c = v i := by simp [f, c, Finsupp.linearCombination_single]
  have hw : g c = w i := by simp [g, c, Finsupp.linearCombination_single]
  change T (v i) = w i
  rw [← hv, ← hw]
  change I.extend (f.rangeRestrict c : LinearMap.range f) = g c
  rw [LinearIsometry.extend_apply]
  exact hL c

private theorem unit_inner_self (u : E) (hu : ‖u‖ = 1) : ⟪u, u⟫_ℂ = 1 := by
  simp [inner_self_eq_norm_sq_to_K, hu]

private theorem exists_phase_align {a b : ℂ} (h : ‖a‖ ^ 2 = ‖b‖ ^ 2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ a = c * b := by
  have hn : ‖a‖ = ‖b‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  by_cases hb : b = 0
  · have ha : a = 0 := norm_eq_zero.1 (hn.trans (by simp [hb]))
    exact ⟨1, norm_one, by simp [ha, hb]⟩
  · exact ⟨a/b, by rw [norm_div, hn, div_self (norm_ne_zero_iff.2 hb)],
      ((div_mul_cancel₀ a hb).symm)⟩

/-- The squared absolute overlap classifies ordered pairs of complex unit rays. -/
theorem exists_isometry_of_projective_overlap_eq [FiniteDimensional ℂ E]
    {u v x y : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hh : ‖⟪u, v⟫_ℂ‖^2 = ‖⟪x, y⟫_ℂ‖^2) :
    ∃ (U : E ≃ₗᵢ[ℂ] E) (c : ℂ), ‖c‖ = 1 ∧ U u = x ∧ U v = c • y := by
  obtain ⟨c, hc, hh⟩ := exists_phase_align hh
  have hyc : ‖c • y‖ = 1 := by rw [norm_smul, hc, hy, mul_one]
  let a : Fin 2 → E := ![u, v]
  let b : Fin 2 → E := ![x, c • y]
  have hInner : ⟪u,v⟫_ℂ = ⟪x,c • y⟫_ℂ := by rw [inner_smul_right]; exact hh
  have hGram (i j : Fin 2) : ⟪a i, a j⟫_ℂ = ⟪b i, b j⟫_ℂ := by
    fin_cases i <;> fin_cases j
    · exact (unit_inner_self u hu).trans (unit_inner_self x hx).symm
    · exact hInner
    · change ⟪v,u⟫_ℂ = ⟪c • y,x⟫_ℂ
      rw [← inner_conj_symm (𝕜 := ℂ) v u, ← inner_conj_symm (𝕜 := ℂ) (c • y) x, hInner]
    · exact (unit_inner_self v hv).trans (unit_inner_self (c • y) hyc).symm
  obtain ⟨U, hU⟩ := exists_isometry_of_gram_eq hGram
  exact ⟨U, c, hc, hU 0, hU 1⟩

/-- Every simultaneous-unitary invariant kernel that is phase invariant in the second argument
is fixed on pairs with equal squared overlap. -/
theorem projective_kernel_eq_of_overlap_eq [FiniteDimensional ℂ E] {α : Type*} (K : E → E → α)
    (hU : ∀ (U : E ≃ₗᵢ[ℂ] E) u v, K (U u) (U v) = K u v)
    (hPhase : ∀ c : ℂ, ‖c‖ = 1 → ∀ u v, K u (c • v) = K u v)
    {u v x y : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hh : ‖⟪u, v⟫_ℂ‖^2 = ‖⟪x, y⟫_ℂ‖^2) : K u v = K x y := by
  obtain ⟨U, c, hc, h₁, h₂⟩ := exists_isometry_of_projective_overlap_eq hu hv hx hy hh
  rw [← hU U u v, h₁, h₂, hPhase c hc]

/-- An orthogonal unit pair parametrizes the full range of squared projective overlaps. -/
noncomputable def projectiveSlice (e f : E) (t : ℝ) : E :=
  (Real.sqrt t : ℂ) • e + (Real.sqrt (1-t) : ℂ) • f

theorem projectiveSlice_unit_overlap {e f : E} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hO : ⟪e,f⟫_ℂ = 0) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖projectiveSlice e f t‖ = 1 ∧ ‖⟪e,projectiveSlice e f t⟫_ℂ‖^2 = t := by
  have ht' : 0 ≤ 1-t := sub_nonneg.2 ht.2
  have h₁ : ‖(Real.sqrt t : ℂ) • e‖^2 = t := by
    rw [norm_smul, he, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ht.1]
  have h₂ : ‖(Real.sqrt (1-t) : ℂ) • f‖^2 = 1-t := by
    rw [norm_smul, hf, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ht']
  have hh : ⟪(Real.sqrt t : ℂ) • e,(Real.sqrt (1-t) : ℂ) • f⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, hO, mul_zero, mul_zero]
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
    unfold projectiveSlice
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hh, ← sq, ← sq,
      h₁, h₂, one_pow]
    ring
  · unfold projectiveSlice
    rw [inner_add_right, inner_smul_right, inner_smul_right, hO, mul_zero, add_zero,
      unit_inner_self e he, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ht.1]

/-- On the unit sphere an invariant projective kernel has a single scalar argument. -/
theorem projective_kernel_eq_slice [FiniteDimensional ℂ E] {α : Type*} (K : E → E → α)
    (hU : ∀ (U : E ≃ₗᵢ[ℂ] E) u v, K (U u) (U v) = K u v)
    (hPhase : ∀ c : ℂ, ‖c‖ = 1 → ∀ u v, K u (c • v) = K u v)
    {u v e f : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hO : ⟪e,f⟫_ℂ = 0) :
    K u v = K e (projectiveSlice e f (‖⟪u,v⟫_ℂ‖^2)) := by
  have hnorm : ‖⟪u,v⟫_ℂ‖ ≤ 1 := by simpa only [hu, hv, mul_one] using norm_inner_le_norm u v
  have ht : ‖⟪u,v⟫_ℂ‖^2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg _, pow_le_one₀ (norm_nonneg _) hnorm⟩
  obtain ⟨hw,hW⟩ := projectiveSlice_unit_overlap he hf hO ht
  exact projective_kernel_eq_of_overlap_eq K hU hPhase hu hv he hw hW.symm

end ReflectionEntropy
