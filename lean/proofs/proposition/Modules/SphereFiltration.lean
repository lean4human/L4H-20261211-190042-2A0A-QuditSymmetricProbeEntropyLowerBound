import HarmonicDimensions
import Mathlib.Algebra.MvPolynomial.Funext

open MvPolynomial

namespace ReflectionHarmonics

variable {d p q : ℕ}

noncomputable def evaluateAt (v : Fin d → ℂ) : Poly d →+* ℂ :=
  eval (Sum.elim v (fun i => star (v i)))

theorem evaluateAt_radius (v : Fin d → ℂ) :
    evaluateAt v (radius d) = ((∑ i, Complex.normSq (v i) : ℝ) : ℂ) := by
  unfold radius
  rw [map_sum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  change eval (Sum.elim v (fun i => star (v i))) (X (Sum.inl i)) *
    eval (Sum.elim v (fun i => star (v i))) (X (Sum.inr i)) = _
  rw [eval_X, eval_X]
  exact Complex.mul_conj (v i)

theorem evaluateAt_symbol (x : OccupationPair d p q → ℂ) (v : Fin d → ℂ) :
    evaluateAt v (symbol x : Poly d) =
      ∑ s : OccupationPair d p q, (symbolWeight s * x s) *
        (∏ i : Fin d, v i ^ (s.1 : Multiset (Fin d)).count i) *
        (∏ i : Fin d, (star (v i)) ^ (s.2 : Multiset (Fin d)).count i) := by
  change evaluateAt v (∑ s, monomial (occupationExponent d p q s).val (symbolWeight s * x s)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  unfold evaluateAt
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fintype.prod_sum_type]
  simp [mul_assoc]

theorem evaluateAt_scale (v : Fin d → ℂ) (a : ℂ) (f : Bidegree d p q) :
    evaluateAt (fun i => a * v i) f = (a ^ p * (star a) ^ q) * evaluateAt v f := by
  obtain ⟨x, rfl⟩ := (occupationSymbol d p q).surjective f
  change evaluateAt _ (symbol x : Poly d) = _ * evaluateAt v (symbol x : Poly d)
  rw [evaluateAt_symbol, evaluateAt_symbol, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hp := (Sym.equivNatSumOfFintype (Fin d) p s.1).property
  have hq := (Sym.equivNatSumOfFintype (Fin d) q s.2).property
  simp only [Sym.coe_equivNatSumOfFintype_apply_apply] at hp hq
  simp only [star_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hp, hq]
  ring

theorem evaluateAt_real_scale (v : Fin d → ℂ) (r : ℝ) (f : Bidegree d p q) :
    evaluateAt (fun i => (r : ℂ) * v i) f = (r : ℂ) ^ (p + q) * evaluateAt v f := by
  rw [evaluateAt_scale, Complex.star_def, Complex.conj_ofReal, pow_add]

theorem evaluateAt_unit_phase (v : Fin d → ℂ) {a : ℂ} (ha : Complex.normSq a = 1)
    (f : Bidegree d p p) :
    evaluateAt (fun i => a * v i) f = evaluateAt v f := by
  rw [evaluateAt_scale, ← mul_pow, Complex.star_def, Complex.mul_conj, ha,
    Complex.ofReal_one, one_pow, one_mul]

private noncomputable def realCoordinates (d : ℕ) : Poly d →ₐ[ℂ] Poly d :=
  aeval (Sum.elim (fun i => z i + C Complex.I * w i) (fun i => z i - C Complex.I * w i))

private noncomputable def complexCoordinates (d : ℕ) : Poly d →ₐ[ℂ] Poly d :=
  aeval (Sum.elim (fun i => C (1 / 2) * (z i + w i))
    (fun i => C (-Complex.I / 2) * (z i - w i)))

private theorem realCoordinates_injective (d : ℕ) : Function.Injective (realCoordinates d) := by
  have hi : Complex.I * (-Complex.I / 2) = 1 / 2 := by
    rw [← mul_div_assoc, mul_neg, Complex.I_mul_I]
    norm_num
  have h : (complexCoordinates d).comp (realCoordinates d) = AlgHom.id ℂ (Poly d) := by
    apply MvPolynomial.algHom_ext
    rintro (i | i) <;>
      simp [realCoordinates, complexCoordinates, z, w, C_mul'] <;>
      simp only [smul_sub, smul_smul, hi] <;> module
  have hl : Function.LeftInverse (complexCoordinates d) (realCoordinates d) :=
    fun f => congrArg (fun g : Poly d →ₐ[ℂ] Poly d => g f) h
  exact hl.injective

/-- Restriction to conjugate pairs detects equality of formal polynomials. -/
theorem evaluateAt_injective (d : ℕ) :
    Function.Injective (fun f : Poly d => fun v : Fin d → ℂ => evaluateAt v f) := by
  intro f g h
  apply realCoordinates_injective d
  apply MvPolynomial.funext_set (fun _ => Set.range ((↑) : ℝ → ℂ))
    (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
  intro a ha
  have ht (j : Variables d) : a j ∈ Set.range ((↑) : ℝ → ℂ) := ha j (Set.mem_univ j)
  choose b hb using ht
  let v (i : Fin d) : ℂ := Complex.mk (b (Sum.inl i)) (b (Sum.inr i))
  have hv (j : Variables d) :
      (aeval a : Poly d →ₐ[ℂ] ℂ) ((realCoordinates d) (X j)) =
        Sum.elim v (fun i => star (v i)) j := by
    cases j with
    | inl i =>
      simp [realCoordinates, z, w, ← hb, v]
      apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    | inr i =>
      simp [realCoordinates, z, w, ← hb, v]
      apply Complex.ext <;> simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  have he (x : Poly d) : eval a (realCoordinates d x) = evaluateAt v x := by
    have heq : (aeval a : Poly d →ₐ[ℂ] ℂ).comp (realCoordinates d) =
        aeval (Sum.elim v (fun i => star (v i))) := by
      apply MvPolynomial.algHom_ext
      intro j
      simpa only [AlgHom.comp_apply, aeval_X] using hv j
    exact congrArg (fun g : Poly d →ₐ[ℂ] ℂ => g x) heq
  rw [he, he]
  exact congrFun h v

abbrev UnitSphere (d : ℕ) := {v : Fin d → ℂ // ∑ i, Complex.normSq (v i) = 1}

/-- In positive dimension, a fixed bidegree is recovered from its unit sphere restriction. -/
theorem evaluateAt_sphere_injective (hd : 0 < d) :
    Function.Injective (fun f : Bidegree d p q => fun v : UnitSphere d => evaluateAt v.val f) := by
  intro f g h
  have hnorm (v : Fin d → ℂ) :
      0 < ∑ i, Complex.normSq (v i) →
      evaluateAt v f = evaluateAt v g := by
    intro hv
    let r := Real.sqrt (∑ i, Complex.normSq (v i))
    have hr : 0 < r := Real.sqrt_pos.2 hv
    let u (i : Fin d) := (↑r : ℂ)⁻¹ * v i
    have hu : ∑ i, Complex.normSq (u i) = 1 := by
      change (∑ i, Complex.normSq ((↑r : ℂ)⁻¹ * v i)) = 1
      rw [show ((↑r : ℂ)⁻¹) = (↑(r⁻¹) : ℂ) by simp]
      simp only [Complex.normSq_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
      have hr2 : r ^ 2 = ∑ i, Complex.normSq (v i) := Real.sq_sqrt hv.le
      rw [← hr2]
      field_simp
    have hvu : (fun i => (r : ℂ) * u i) = v := by
      funext i
      change (r : ℂ) * ((r : ℂ)⁻¹ * v i) = v i
      rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_mul]
    rw [← hvu, evaluateAt_real_scale, evaluateAt_real_scale]
    exact congrArg (fun c : ℂ => (r : ℂ) ^ (p + q) * c) (congrFun h ⟨u,hu⟩)
  apply Subtype.ext
  apply evaluateAt_injective
  funext v
  change evaluateAt v (f : Poly d) = evaluateAt v (g : Poly d)
  by_cases hv : v = 0
  · subst v
    let i : Fin d := ⟨0,hd⟩
    let u : Fin d → ℂ := Pi.single i 1
    have hu : ∑ t, Complex.normSq (u t) = 1 := by simp [u, Pi.single_apply]
    have h0 : (fun t => (↑(0 : ℝ) : ℂ) * u t) = 0 := by ext t; simp
    rw [← h0, evaluateAt_real_scale, evaluateAt_real_scale]
    exact congrArg (fun c : ℂ => (↑(0 : ℝ) : ℂ) ^ (p + q) * c) (congrFun h ⟨u,hu⟩)
  · have ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! hs
      exact hv (_root_.funext hs)
    have hpos : 0 < Complex.normSq (v i) :=
      lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm (fun h₀ => hi (Complex.normSq_eq_zero.mp h₀)))
    exact hnorm v (hpos.trans_le
      (Finset.single_le_sum (f := fun t => Complex.normSq (v t))
        (fun t _ => Complex.normSq_nonneg (v t)) (Finset.mem_univ i)))

/-- Radial lifts agree under restriction to the unit sphere. -/
theorem evaluateAt_radius_pow_mul (v : Fin d → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1)
    (j : ℕ) (f : Poly d) : evaluateAt v (radius d ^ j * f) = evaluateAt v f := by
  rw [map_mul, map_pow, evaluateAt_radius, hv, Complex.ofReal_one, one_pow, one_mul]

noncomputable def sphereRestriction (d p q : ℕ) :
    Bidegree d p q →ₗ[ℂ] (UnitSphere d → ℂ) :=
  LinearMap.pi (fun v =>
    (aeval (Sum.elim v.val (fun i => star (v.val i))) : Poly d →ₐ[ℂ] ℂ).toLinearMap.comp
      (Bidegree d p q).subtype)

/-- The degree-`n` polynomial space in the projective sphere filtration. -/
noncomputable def spherePolynomials (d n : ℕ) : Submodule ℂ (UnitSphere d → ℂ) :=
  LinearMap.range (sphereRestriction d n n)

theorem spherePolynomials_mono (d : ℕ) : Monotone (spherePolynomials d) := by
  intro k n hk
  rintro x ⟨f, rfl⟩
  have hdeg := radius_pow_mul_mem_bidegree f.property (n - k)
  rw [Nat.sub_add_cancel hk] at hdeg
  refine ⟨⟨radius d ^ (n - k) * f.val, hdeg⟩, ?_⟩
  funext v
  exact evaluateAt_radius_pow_mul v.val v.property (n - k) f.val

theorem finrank_spherePolynomials (hd : 0 < d) (n : ℕ) :
    Module.finrank ℂ (spherePolynomials d n) = (Nat.choose (n + d - 1) n) ^ 2 := by
  have hi : Function.Injective (sphereRestriction d n n) := evaluateAt_sphere_injective hd
  unfold spherePolynomials
  rw [← (LinearEquiv.ofInjective _ hi).finrank_eq, finrank_bidegree, pow_two]

/-- The harmonic representative of a coset in the sphere filtration. -/
theorem existsUnique_sphere_harmonic (hd : 0 < d) {n : ℕ} {v : UnitSphere d → ℂ}
    (hv : v ∈ spherePolynomials d (n + 1)) :
    ∃! h : Bidegree d (n + 1) (n + 1), contract d (h : Poly d) = 0 ∧
      v - sphereRestriction d (n + 1) (n + 1) h ∈ spherePolynomials d n := by
  obtain ⟨f, rfl⟩ := hv
  obtain ⟨h, ⟨hh, hΔ, g, hfg⟩, huniq⟩ := existsUnique_harmonic_mod_radius hd f.property
  refine ⟨⟨h, hh⟩, ⟨hΔ, ⟨g, ?_⟩⟩, ?_⟩
  · funext u
    change evaluateAt u.val (g : Poly d) = evaluateAt u.val (f : Poly d) - evaluateAt u.val h
    rw [hfg, map_add, map_mul, evaluateAt_radius, u.property, Complex.ofReal_one, one_mul,
      add_sub_cancel_left]
  · rintro k ⟨hk, g', hfg'⟩
    apply Subtype.ext
    apply huniq
    refine ⟨k.property, hk, g', ?_⟩
    have hr : radius d * (g' : Poly d) ∈ Bidegree d (n + 1) (n + 1) := by
      simpa [add_comm] using radius_pow_mul_mem_bidegree g'.property 1
    have he : f = ⟨(k : Poly d) + radius d * (g' : Poly d), Submodule.add_mem _ k.property hr⟩ := by
      apply (evaluateAt_sphere_injective hd)
      funext u
      change evaluateAt u.val (f : Poly d) =
        evaluateAt u.val ((k : Poly d) + radius d * (g' : Poly d))
      rw [map_add, map_mul, evaluateAt_radius, u.property, Complex.ofReal_one, one_mul]
      have hu : evaluateAt u.val (g' : Poly d) =
        evaluateAt u.val (f : Poly d) - evaluateAt u.val (k : Poly d) := congrFun hfg' u
      rw [hu, add_sub_cancel]
    exact congrArg Subtype.val he

/-- On the sphere, the unique Fischer expansion evaluates to the sum of its harmonic pieces. -/
theorem evaluateAt_fischer (hd : 0 < d) {n : ℕ} {f : Poly d} (hf : f ∈ Bidegree d n n) :
    ∃! h : Fin (n + 1) → Poly d,
      (∀ i, h i ∈ Bidegree d (n - i.val) (n - i.val) ∧ contract d (h i) = 0) ∧
      f = (∑ i : Fin (n + 1), radius d ^ i.val * h i) ∧
      ∀ v : Fin d → ℂ, (∑ i, Complex.normSq (v i) = 1) →
        evaluateAt v f = ∑ i, evaluateAt v (h i) := by
  obtain ⟨h, ⟨hh, hsum⟩, huniq⟩ := fischer_decomposition hd hf
  refine ⟨h, ⟨hh, hsum, ?_⟩, fun g hg => huniq g ⟨hg.1, hg.2.1⟩⟩
  intro v hv
  rw [hsum, map_sum]
  exact Finset.sum_congr rfl (fun i _ => evaluateAt_radius_pow_mul v hv i.val (h i))


end ReflectionHarmonics
