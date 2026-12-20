import Bihomogeneous
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.Analysis.Real.Sqrt

open MvPolynomial

namespace ReflectionHarmonics

abbrev OccupationPair (d p q : ℕ) := Sym (Fin d) p × Sym (Fin d) q
abbrev Exponent (d p q : ℕ) :=
  {m : Variables d →₀ ℕ // Finsupp.weight (bidegreeWeight d) m = (p, q)}

variable {d p q : ℕ}

/-- Exponents are the multiplicities in the two occupation multisets. -/
noncomputable def occupationExponent (d p q : ℕ) :
    OccupationPair d p q ≃ Exponent d p q :=
  ((Sym.equivNatSumOfFintype (Fin d) p).prodCongr
    (Sym.equivNatSumOfFintype (Fin d) q)).trans <|
      (Equiv.subtypeProdEquivProd
        (p := fun a : Fin d → ℕ => ∑ i, a i = p)
        (q := fun b : Fin d → ℕ => ∑ i, b i = q)).symm.trans <|
      ((Equiv.sumArrowEquivProdArrow (Fin d) (Fin d) ℕ).symm.subtypeEquiv
        (q := fun a : Variables d → ℕ =>
          (∑ i : Fin d, a (Sum.inl i)) = p ∧ (∑ i : Fin d, a (Sum.inr i)) = q)
        (fun _ => Iff.rfl)).trans
      (Finsupp.equivFunOnFinite.symm.subtypeEquiv (by
        intro a
        change ((∑ i : Fin d, a (Sum.inl i)) = p ∧ (∑ i : Fin d, a (Sum.inr i)) = q) ↔
          Finsupp.weight (bidegreeWeight d) (Finsupp.equivFunOnFinite.symm a) = (p, q)
        rw [weight_eq_sums]
        exact iff_of_eq (Prod.mk.injEq _ _ _ _).symm))

@[simp] theorem occupationExponent_inl (s : OccupationPair d p q) (i : Fin d) :
    (occupationExponent d p q s).val (Sum.inl i) = (s.1 : Multiset (Fin d)).count i := rfl

@[simp] theorem occupationExponent_inr (s : OccupationPair d p q) (i : Fin d) :
    (occupationExponent d p q s).val (Sum.inr i) = (s.2 : Multiset (Fin d)).count i := rfl

/-- Coefficient for a unit occupation vector evaluated on a pure power. -/
noncomputable def occupationFactor {n : ℕ} (s : Sym (Fin d) n) : ℂ :=
  (Real.sqrt ((n.factorial : ℝ) /
    ∏ i : Fin d, (((s : Multiset (Fin d)).count i).factorial : ℝ)) : ℝ)

theorem occupationFactor_ne_zero {n : ℕ} (s : Sym (Fin d) n) :
    occupationFactor s ≠ 0 := by
  have h : 0 < (n.factorial : ℝ) /
      ∏ i : Fin d, (((s : Multiset (Fin d)).count i).factorial : ℝ) := by positivity
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 h).ne'

noncomputable def symbolWeight (s : OccupationPair d p q) : ℂ :=
  occupationFactor s.1 * occupationFactor s.2

theorem symbolWeight_ne_zero (s : OccupationPair d p q) : symbolWeight s ≠ 0 :=
  mul_ne_zero (occupationFactor_ne_zero _) (occupationFactor_ne_zero _)

/-- The first coordinate indexes powers of `z`, the second powers of `w`.
For matrix entries in the convention `z† X z`, use the transposed coordinate array. -/
noncomputable def symbol (x : OccupationPair d p q → ℂ) : Bidegree d p q :=
  ⟨∑ s : OccupationPair d p q,
      monomial (occupationExponent d p q s).val (symbolWeight s * x s),
    Submodule.sum_mem _ (fun s _ =>
      isWeightedHomogeneous_monomial _ _ _ (occupationExponent d p q s).property)⟩

theorem coeff_symbol (x : OccupationPair d p q → ℂ) (s : OccupationPair d p q) :
    (symbol x : Poly d).coeff (occupationExponent d p q s).val = symbolWeight s * x s := by
  classical
  unfold symbol
  rw [coeff_sum, Finset.sum_eq_single s]
  · simp
  · intro t _ hts
    have h : (occupationExponent d p q t).val ≠ (occupationExponent d p q s).val :=
      fun he => hts ((occupationExponent d p q).injective (Subtype.ext he))
    simp [h]
  · simp

/-- Rescaled monomial coefficients give a linear equivalence with occupation arrays. -/
noncomputable def occupationSymbol (d p q : ℕ) :
    (OccupationPair d p q → ℂ) ≃ₗ[ℂ] Bidegree d p q where
  toFun := symbol
  invFun f s := (symbolWeight s)⁻¹ *
    (f : Poly d).coeff (occupationExponent d p q s).val
  left_inv x := by
    funext s
    change (symbolWeight s)⁻¹ *
      (symbol x : Poly d).coeff (occupationExponent d p q s).val = x s
    rw [coeff_symbol, ← mul_assoc, inv_mul_cancel₀ (symbolWeight_ne_zero s), one_mul]
  right_inv f := by
    apply Subtype.ext
    ext m
    by_cases hm : Finsupp.weight (bidegreeWeight d) m = (p, q)
    · let s := (occupationExponent d p q).symm ⟨m, hm⟩
      have hs : (occupationExponent d p q s).val = m :=
        congrArg Subtype.val ((occupationExponent d p q).apply_symm_apply ⟨m, hm⟩)
      rw [← hs, coeff_symbol, ← mul_assoc, mul_inv_cancel₀ (symbolWeight_ne_zero s), one_mul]
    · have hf : (f : Poly d).coeff m = 0 := by
        by_contra h
        exact hm (f.property h)
      rw [hf]
      classical
      unfold symbol
      rw [coeff_sum]
      apply Finset.sum_eq_zero
      intro s _
      have hs : (occupationExponent d p q s).val ≠ m := by
        intro he
        apply hm
        rw [← he]
        exact (occupationExponent d p q s).property
      simp [hs]
  map_add' x y := by
    apply Subtype.ext
    simp only [symbol, Submodule.coe_add, Pi.add_apply, mul_add, map_add, Finset.sum_add_distrib]
  map_smul' c x := by
    apply Subtype.ext
    change (∑ s, monomial (occupationExponent d p q s).val (symbolWeight s * (c * x s))) =
      c • ∑ s, monomial (occupationExponent d p q s).val (symbolWeight s * x s)
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [smul_monomial, smul_eq_mul, mul_left_comm]


end ReflectionHarmonics
