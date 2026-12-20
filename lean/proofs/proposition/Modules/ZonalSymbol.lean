import PhysicalZonal

open Matrix Polynomial
open scoped BigOperators InnerProductSpace

namespace ReflectionEntropy

private theorem occupationFactor_sq {d n : ℕ} (s : Sym (Fin d) n) :
    ReflectionHarmonics.occupationFactor s ^ 2 = (occupationMultiplicity s : ℂ) := by
  unfold ReflectionHarmonics.occupationFactor
  rw [← occupationMultiplicity_factorial, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity),
    Complex.ofReal_natCast]

private theorem symbol_zonal_sum {d n : ℕ} (i : Fin d) (f : ℕ → ℂ) (v : Fin d → ℂ) :
    ReflectionHarmonics.evaluateAt v (physicalSymbol (zonalVector (n:=n) i f) : ReflectionHarmonics.Poly d) =
      ∑ s : Sym (Fin d) n, (occupationMultiplicity s : ℂ) *
        f ((s : Multiset (Fin d)).count i) *
        ∏ j : Fin d, ((Complex.normSq (v j) : ℝ):ℂ) ^ (s : Multiset (Fin d)).count j := by
  rw [physicalSymbol_eval, dotProduct, Fintype.sum_prod_type]
  have hs (s t : Sym (Fin d) n) :
      star (coherentPairStandard n v (s,t)) * zonalVector (n:=n) i f (s,t) =
        if t = s then (occupationMultiplicity s : ℂ) *
          f ((s : Multiset (Fin d)).count i) *
          ∏ j : Fin d, ((Complex.normSq (v j) : ℝ):ℂ) ^ (s : Multiset (Fin d)).count j
        else 0 := by
    by_cases h : t=s
    · subst t
      simp only [ite_true, zonalVector, coherentPairStandard, star_mul, occupationPower,
        map_prod, map_pow, ReflectionHarmonics.occupationFactor, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
      have he (j : Fin d) : v j * star (v j) = (Complex.normSq (v j) : ℂ) := Complex.mul_conj _
      have hprod : (∏ j : Fin d, v j ^ (s : Multiset (Fin d)).count j *
        star (v j) ^ (s : Multiset (Fin d)).count j) =
          ∏ j : Fin d, ((Complex.normSq (v j) : ℝ):ℂ) ^ (s : Multiset (Fin d)).count j := by
        apply Finset.prod_congr rfl
        intro j _
        rw [← mul_pow, he]
      have hfac := occupationFactor_sq s
      unfold ReflectionHarmonics.occupationFactor at hfac
      rw [pow_two] at hfac
      rw [← hfac, ← hprod, Finset.prod_mul_distrib]
      simp only [starRingEnd_apply]
      ring
    · simp [zonalVector, h, Ne.symm h]
  simp only [Pi.star_apply, hs, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem occupationWeight_word_sum {d n : ℕ} (f : Sym (Fin d) n → ℂ) :
    (∑ u : Word d n, f (wordOccupation u)) =
      ∑ s : Sym (Fin d) n, (occupationMultiplicity s : ℂ) * f s := by
  classical
  rw [← Fintype.sum_fiberwise wordOccupation (fun u : Word d n => f (wordOccupation u))]
  apply Finset.sum_congr rfl
  intro s _
  have he (u : {u : Word d n // wordOccupation u = s}) : f (wordOccupation u.val) = f s :=
    congrArg f u.property
  have hc : Fintype.card {u : Word d n // wordOccupation u = s} = occupationMultiplicity s := by
    unfold occupationMultiplicity
    exact Fintype.card_ofFinset (Finset.univ.filter (fun u : Word d n => wordOccupation u = s)) (fun u => by change u ∈ Finset.univ.filter (fun w : Word d n => wordOccupation w = s) ↔ wordOccupation u = s; simp)
  simp only [he, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul, Finset.card_univ, hc]

private theorem aggregate_occupation_term {d n : ℕ} (h : Fin d → ℂ) (i : Fin d) (r : ℕ)
    (hh : ∑ j, h j = 1) :
    (∑ s : Sym (Fin d) n, if (s : Multiset (Fin d)).count i = r then
       (occupationMultiplicity s : ℂ) *
        ∏ j : Fin d, h j ^ (s : Multiset (Fin d)).count j else 0) =
      (n.choose r : ℂ) * h i ^ r * (1-h i)^(n-r) := by
  classical
  let F : Fin d → ℂ[X] :=
    fun j => if j = i then C (h j) * X else C (h j)
  have hsum : (∑ j, F j) = C (h i) * X + C (1-h i) := by
    unfold F
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    rw [Finset.sum_congr rfl (fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)), ite_eq_left rfl,
      ← map_sum, add_comm]
    have he := Finset.sum_erase_add (Finset.univ : Finset (Fin d)) h (Finset.mem_univ i)
    rw [hh] at he
    congr 2
    exact eq_sub_of_add_eq he
  have hpow : (∑ j, F j)^n = ∑ u : Word d n, ∏ t, F (u t) := by
    rw [Finset.sum_pow', Fintype.piFinset_univ]
  have hterm (u : Word d n) :
      (∏ t, F (u t)) =
        C (∏ j : Fin d, h j ^ (wordOccupation u : Multiset (Fin d)).count j) *
          X ^ (wordOccupation u : Multiset (Fin d)).count i := by
    rw [word_product_eq_occupation]
    unfold F
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    rw [Finset.prod_congr rfl (fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]),
      ite_eq_left rfl, mul_pow, ← map_pow]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    rw [map_mul, map_prod]
    simp only [map_pow, mul_assoc]
  have hcoeff := congrArg (fun P : ℂ[X] => P.coeff r) hpow
  rw [hsum, finsetSum_coeff] at hcoeff
  simp_rw [hterm, coeff_C_mul_X_pow] at hcoeff
  have hR : ((C (h i) * X + C (1-h i))^n : ℂ[X]).coeff r =
      (n.choose r : ℂ) * h i ^ r * (1-h i) ^ (n-r) := by
    rw [add_pow, finsetSum_coeff]
    have hterm (j : ℕ) : (C (h i) * X)^j * C (1-h i)^(n-j) * (n.choose j : ℂ[X]) =
        C ((h i)^j * (1-h i)^(n-j) * (n.choose j:ℂ)) * X^j := by
      rw [mul_pow, ← map_pow, ← map_pow, map_mul, map_mul, map_natCast]
      ring
    simp only [hterm, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single r]
    · simp; ring
    · intro j _ hj
      simp [Ne.symm hj]
    · intro hr
      have h := Nat.choose_eq_zero_of_lt (show n < r by simpa using hr)
      simp [h]
  rw [hR] at hcoeff
  rw [occupationWeight_word_sum (d:=d) (n:=n) (fun s : Sym (Fin d) n => if r = (s : Multiset (Fin d)).count i then
      ∏ j : Fin d, h j ^ (s : Multiset (Fin d)).count j else 0)] at hcoeff
  refine Eq.trans ?_ hcoeff.symm
  apply Finset.sum_congr rfl
  intro s _
  by_cases he : (s : Multiset (Fin d)).count i = r
  · rw [ite_eq_left he, ite_eq_left he.symm]
  · rw [ite_eq_right he, ite_eq_right (Ne.symm he), mul_zero]




theorem physicalSymbol_zonal_bernstein {d n : ℕ} (i : Fin d) (f : ℕ → ℂ)
    (v : ReflectionHarmonics.UnitSphere d) :
    ReflectionHarmonics.evaluateAt v.val
        (physicalSymbol (zonalVector (n:=n) i f) : ReflectionHarmonics.Poly d) =
      ∑ r ∈ Finset.range (n+1), f r * (n.choose r : ℂ) *
        ((Complex.normSq (v.val i) : ℝ):ℂ)^r *
        (1-(Complex.normSq (v.val i) : ℂ))^(n-r) := by
  let h : Fin d → ℂ := fun j => (Complex.normSq (v.val j) : ℂ)
  have hh : ∑ j, h j = 1 := by
    unfold h
    rw [← Complex.ofReal_sum, v.property, Complex.ofReal_one]
  rw [symbol_zonal_sum]
  change (∑ s : Sym (Fin d) n, (occupationMultiplicity s:ℂ) *
    f ((s:Multiset (Fin d)).count i) * ∏ j, h j ^ (s:Multiset (Fin d)).count j) = _
  let g : Sym (Fin d) n → Fin (n+1) := fun s =>
    ⟨(s:Multiset (Fin d)).count i,
      Nat.lt_succ_of_le (by simpa using Multiset.count_le_card i (s:Multiset (Fin d)))⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g:=g) (t:=Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro r _
  have hs : (∑ s ∈ Finset.univ with g s = r, (occupationMultiplicity s:ℂ) *
      f ((s:Multiset (Fin d)).count i) * ∏ j, h j ^ (s:Multiset (Fin d)).count j) =
      f r.val * ∑ s ∈ Finset.univ with g s = r, (occupationMultiplicity s:ℂ) *
        ∏ j, h j ^ (s:Multiset (Fin d)).count j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hmem
    have he := congrArg Fin.val (Finset.mem_filter.mp hmem).2
    change (s:Multiset (Fin d)).count i = r.val at he
    rw [he]
    ring
  rw [hs]
  have hfilter : (∑ s ∈ Finset.univ with g s = r, (occupationMultiplicity s:ℂ) *
      ∏ j, h j ^ (s:Multiset (Fin d)).count j) =
      ∑ s : Sym (Fin d) n, if (s:Multiset (Fin d)).count i = r.val then
        (occupationMultiplicity s:ℂ) * ∏ j, h j ^ (s:Multiset (Fin d)).count j else 0 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    have he : g s = r ↔ (s:Multiset (Fin d)).count i = r.val := Fin.ext_iff
    simp only [he]
  rw [hfilter, aggregate_occupation_term h i r hh]
  change _ = f r.val * (n.choose r.val : ℂ) * h i ^ r.val * (1-h i)^(n-r.val)
  ring


end ReflectionEntropy
