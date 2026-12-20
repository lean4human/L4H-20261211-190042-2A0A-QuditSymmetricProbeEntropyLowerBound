import SphereFiltration
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

open Matrix MvPolynomial

namespace ReflectionHarmonics

variable {d p q : ℕ}

abbrev CoordMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- The holomorphic variables are the first group. The second group uses conjugate coefficients. -/
noncomputable def pullbackVariable (A : CoordMatrix d) : Variables d → Poly d :=
  Sum.elim (fun i => ∑ j, C (A i j) * z j)
    (fun i => ∑ j, C (star (A i j)) * w j)

/-- Pullback by `(z,w) ↦ (Az, conj(A)w)`. -/
noncomputable def polyPullback (A : CoordMatrix d) : Poly d →ₐ[ℂ] Poly d :=
  aeval (pullbackVariable A)

theorem polyPullback_X (A : CoordMatrix d) (i : Variables d) :
    polyPullback A (X i) = pullbackVariable A i := aeval_X _ _

theorem pullbackVariable_degree (A : CoordMatrix d) (i : Variables d) :
    (pullbackVariable A i).IsWeightedHomogeneous (bidegreeWeight d) (bidegreeWeight d i) := by
  cases i with
  | inl i =>
    change (∑ j : Fin d, C (A i j) * z j) ∈ Bidegree d 1 0
    apply Submodule.sum_mem
    intro j _
    have hz : (z j).IsWeightedHomogeneous (bidegreeWeight d) (1, 0) :=
      isWeightedHomogeneous_monomial _ _ _ (by rw [Finsupp.weight_single]; rfl)
    exact hz.C_mul (A i j)
  | inr i =>
    change (∑ j : Fin d, C (star (A i j)) * w j) ∈ Bidegree d 0 1
    apply Submodule.sum_mem
    intro j _
    have hw : (w j).IsWeightedHomogeneous (bidegreeWeight d) (0, 1) :=
      isWeightedHomogeneous_monomial _ _ _ (by rw [Finsupp.weight_single]; rfl)
    exact hw.C_mul (star (A i j))

theorem polyPullback_mem_bidegree (A : CoordMatrix d) {f : Poly d}
    (hf : f ∈ Bidegree d p q) : polyPullback A f ∈ Bidegree d p q := by
  classical
  rw [f.as_sum, map_sum]
  apply Submodule.sum_mem
  intro m hm
  have h := hf (mem_support_iff.mp hm)
  rw [monomial_eq, map_mul]
  have hprod : polyPullback A (m.prod (fun i e => X i ^ e : Variables d → ℕ → Poly d)) ∈
      Bidegree d p q := by
    rw [Finsupp.prod, map_prod]
    change (∏ i ∈ m.support, polyPullback A (X i ^ m i)).IsWeightedHomogeneous
      (bidegreeWeight d) (p, q)
    rw [← h, Finsupp.weight_apply, Finsupp.sum]
    apply IsWeightedHomogeneous.prod
    intro i _
    rw [map_pow, polyPullback_X]
    exact (pullbackVariable_degree A i).pow (m i)
  rw [show polyPullback A (C (f.coeff m)) = C (f.coeff m) from aeval_C _ _]
  exact hprod.C_mul _

theorem evaluateAt_polyPullback (A : CoordMatrix d) (v : Fin d → ℂ) (f : Poly d) :
    evaluateAt v (polyPullback A f) = evaluateAt (A *ᵥ v) f := by
  let E (x : Fin d → ℂ) : Poly d →ₐ[ℂ] ℂ := aeval (Sum.elim x (fun i => star (x i)))
  have h : (E v).comp (polyPullback A) = E (A *ᵥ v) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, polyPullback_X]
    cases i <;> simp [E, pullbackVariable, z, w, Matrix.mulVec, dotProduct, mul_comm]
  exact congrArg (fun g : Poly d →ₐ[ℂ] ℂ => g f) h

@[simp] theorem polyPullback_one (d : ℕ) : polyPullback (1 : CoordMatrix d) = AlgHom.id ℂ _ := by
  apply AlgHom.ext
  intro f
  apply evaluateAt_injective
  funext v
  change evaluateAt v (polyPullback (1 : CoordMatrix d) f) = evaluateAt v f
  rw [evaluateAt_polyPullback, one_mulVec]

/-- Pullbacks reverse the order of matrix multiplication. -/
theorem polyPullback_mul (A B : CoordMatrix d) :
    polyPullback (A * B) = (polyPullback B).comp (polyPullback A) := by
  apply AlgHom.ext
  intro f
  apply evaluateAt_injective
  funext v
  change evaluateAt v (polyPullback (A * B) f) =
    evaluateAt v (polyPullback B (polyPullback A f))
  rw [evaluateAt_polyPullback, evaluateAt_polyPullback, evaluateAt_polyPullback, mulVec_mulVec]

noncomputable def bidegreePullback (A : CoordMatrix d) (p q : ℕ) :
    Bidegree d p q →ₗ[ℂ] Bidegree d p q :=
  (polyPullback A).toLinearMap.restrict (fun _ hf => polyPullback_mem_bidegree A hf)

/-- The usual left action of the unitary group uses pullback by the inverse. -/
noncomputable def bidegreeRepresentation (d p q : ℕ) :
    unitary (CoordMatrix d) →* Module.End ℂ (Bidegree d p q) where
  toFun U := bidegreePullback (U : CoordMatrix d)ᴴ p q
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    change polyPullback ((1 : CoordMatrix d)ᴴ) f.val = f.val
    rw [conjTranspose_one, polyPullback_one]
    rfl
  map_mul' U V := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    change polyPullback (((U : CoordMatrix d) * (V : CoordMatrix d))ᴴ) f.val =
      polyPullback (U : CoordMatrix d)ᴴ (polyPullback (V : CoordMatrix d)ᴴ f.val)
    rw [conjTranspose_mul, polyPullback_mul]
    rfl

theorem normSq_mulVec_eq (A : CoordMatrix d) (hA : Aᴴ * A = 1) (v : Fin d → ℂ) :
    (∑ i, Complex.normSq ((A *ᵥ v) i)) = ∑ i, Complex.normSq (v i) := by
  have hd (x : Fin d → ℂ) :
      star x ⬝ᵥ x = ((∑ i, Complex.normSq (x i) : ℝ) : ℂ) := by
    rw [dotProduct, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact (mul_comm _ _).trans (Complex.mul_conj (x i))
  apply Complex.ofReal_injective
  rw [← hd, ← hd, Matrix.star_mulVec, dotProduct_mulVec, vecMul_vecMul, hA, vecMul_one]

theorem polyPullback_radius (A : CoordMatrix d) (hA : Aᴴ * A = 1) :
    polyPullback A (radius d) = radius d := by
  apply evaluateAt_injective
  funext v
  change evaluateAt v (polyPullback A (radius d)) = evaluateAt v (radius d)
  rw [evaluateAt_polyPullback, evaluateAt_radius, evaluateAt_radius, normSq_mulVec_eq A hA]

noncomputable def sphereTransport (A : CoordMatrix d) (hA : Aᴴ * A = 1)
    (v : UnitSphere d) : UnitSphere d :=
  ⟨A *ᵥ v.val, (normSq_mulVec_eq A hA v.val).trans v.property⟩

theorem sphereRestriction_pullback (A : CoordMatrix d) (hA : Aᴴ * A = 1) (f : Bidegree d p q) :
    sphereRestriction d p q (bidegreePullback A p q f) =
      sphereRestriction d p q f ∘ sphereTransport A hA := by
  funext v
  exact evaluateAt_polyPullback A v.val f.val

theorem sphereRestriction_representation (U : unitary (CoordMatrix d)) (f : Bidegree d p q) :
    sphereRestriction d p q (bidegreeRepresentation d p q U f) =
      sphereRestriction d p q f ∘
        sphereTransport (U : CoordMatrix d)ᴴ
          (by rw [conjTranspose_conjTranspose]; exact Unitary.mul_star_self_of_mem U.property) :=
  sphereRestriction_pullback _ _ f

theorem spherePolynomials_pullback_mem (A : CoordMatrix d) (hA : Aᴴ * A = 1)
    {n : ℕ} {g : UnitSphere d → ℂ} (hg : g ∈ spherePolynomials d n) :
    g ∘ sphereTransport A hA ∈ spherePolynomials d n := by
  obtain ⟨f, rfl⟩ := hg
  exact ⟨bidegreePullback A n n f, sphereRestriction_pullback A hA f⟩

theorem spherePolynomials_pullback_iff (A : CoordMatrix d) (hA : Aᴴ * A = 1) (hA' : A * Aᴴ = 1)
    {n : ℕ} {g : UnitSphere d → ℂ} :
    g ∘ sphereTransport A hA ∈ spherePolynomials d n ↔ g ∈ spherePolynomials d n := by
  have hAadj : (Aᴴ)ᴴ * Aᴴ = 1 := by rwa [conjTranspose_conjTranspose]
  refine ⟨fun hg => ?_, spherePolynomials_pullback_mem A hA⟩
  have h := spherePolynomials_pullback_mem Aᴴ hAadj hg
  have hcomp : (g ∘ sphereTransport A hA) ∘ sphereTransport Aᴴ hAadj = g := by
    funext v
    apply congrArg g
    apply Subtype.ext
    change A *ᵥ (Aᴴ *ᵥ v.val) = v.val
    rw [mulVec_mulVec, hA', one_mulVec]
  rwa [hcomp] at h


end ReflectionHarmonics
