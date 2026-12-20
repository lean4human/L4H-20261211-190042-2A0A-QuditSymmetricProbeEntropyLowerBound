import OccupationBasis

open Matrix MvPolynomial
open scoped BigOperators

namespace ReflectionEntropy

theorem word_product_eq_occupation {d n : ℕ} {R : Type*} [CommMonoid R]
    (f : Fin d → R) (u : Word d n) :
    (∏ i, f (u i)) = ∏ j : Fin d, f j ^ (wordOccupation u : Multiset (Fin d)).count j := by
  rw [← List.prod_ofFn]
  have hmap : List.ofFn (fun i => f (u i)) = (List.ofFn u).map f := by
    simp [List.ofFn_eq_map]
  rw [hmap]
  change ((List.ofFn u).map f).prod = _
  rw [Finset.prod_list_map_count]
  simp only [wordOccupation, Sym.toMultiset, Multiset.coe_count]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro j _ hj
  change f j ^ (List.ofFn u).count j = 1
  rw [List.count_eq_zero_of_not_mem (fun h => hj (List.mem_toFinset.mpr h)), pow_zero]

private noncomputable def occupationExponentSingle {d n : ℕ} (s : Sym (Fin d) n) :
    Fin d →₀ ℕ := (Sym.equivNatSum (Fin d) n s).val

private theorem occupationExponentSingle_injective {d n : ℕ} :
    Function.Injective (occupationExponentSingle (d:=d) (n:=n)) :=
  fun _ _ h => (Sym.equivNatSum (Fin d) n).injective (Subtype.ext h)

private theorem occupationExponentSingle_prod {d n : ℕ} (u : Word d n) :
    (∏ i, (X (u i) : MvPolynomial (Fin d) ℂ)) =
      monomial (occupationExponentSingle (wordOccupation u)) (1:ℂ) := by
  rw [word_product_eq_occupation, prod_X_pow]
  have he : Finsupp.indicator (Finset.univ : Finset (Fin d)) (fun i _ => (wordOccupation u : Multiset (Fin d)).count i) = occupationExponentSingle (wordOccupation u) := by
    ext i
    simp [occupationExponentSingle]
  rw [he]

theorem occupationMultiplicity_multinomial {d n : ℕ} (s : Sym (Fin d) n) :
    occupationMultiplicity s = Nat.multinomial Finset.univ
      (fun i => (s : Multiset (Fin d)).count i) := by
  classical
  let m := occupationExponentSingle s
  let P := (∑ i : Fin d, X i : MvPolynomial (Fin d) ℂ)^n
  have hm : m.sum (fun _ x => x) = n := (Sym.equivNatSum (Fin d) n s).property
  have hmP : P.coeff m = (m.multinomial : ℂ) := by
    simp [P, coeff_sum_X_pow_of_fintype, hm]
  have hP : P = ∑ u : Word d n, monomial (occupationExponentSingle (wordOccupation u)) (1:ℂ) := by
    unfold P
    rw [Finset.sum_pow']
    simp only [Fintype.piFinset_univ, occupationExponentSingle_prod]
  have hcoeff : P.coeff m = (occupationMultiplicity s : ℂ) := by
    rw [hP, coeff_sum]
    have hterm (u : Word d n) :
        (monomial (occupationExponentSingle (wordOccupation u)) (1:ℂ)).coeff m =
          if wordOccupation u = s then 1 else 0 := by
      simp only [coeff_monomial, m, occupationExponentSingle_injective.eq_iff, eq_comm]
    simp only [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      occupationMultiplicity]
  apply Nat.cast_injective (R:=ℂ)
  rw [← hcoeff, hmP, ← Finsupp.multinomial_of_support_subset (Finset.subset_univ m.support)]
  rfl

theorem occupationMultiplicity_factorial {d n : ℕ} (s : Sym (Fin d) n) :
    (occupationMultiplicity s : ℝ) = (n.factorial : ℝ) /
      ∏ i : Fin d, (((s : Multiset (Fin d)).count i).factorial : ℝ) := by
  rw [occupationMultiplicity_multinomial]
  have hs := (Sym.equivNatSumOfFintype (Fin d) n s).property
  simp only [Sym.coe_equivNatSumOfFintype_apply_apply] at hs
  have h := Nat.multinomial_spec Finset.univ (fun i => (s : Multiset (Fin d)).count i)
  rw [hs] at h
  apply (eq_div_iff (by positivity)).mpr
  have hc := congrArg (fun a : ℕ => (a:ℝ)) h
  push_cast at hc
  rwa [mul_comm]


end ReflectionEntropy
