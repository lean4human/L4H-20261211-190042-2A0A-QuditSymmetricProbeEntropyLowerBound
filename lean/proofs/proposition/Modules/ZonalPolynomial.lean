import ZonalSlice

open MvPolynomial
open scoped BigOperators InnerProductSpace

namespace ReflectionHarmonics

variable {d : ℕ}

private def twoSupport (i j : Fin d) (m : Variables d →₀ ℕ) : Prop :=
  ∀ l : Fin d, l ≠ i → l ≠ j → m (Sum.inl l) = 0 ∧ m (Sum.inr l) = 0

private def expAt (i : Fin d) (m : Variables d →₀ ℕ) : ℕ := m (Sum.inl i) + m (Sum.inr i)

private theorem twoSupport_exp_add {i j : Fin d} (hij : i ≠ j) {k : ℕ}
    {m : Variables d →₀ ℕ} (hm : Finsupp.weight (bidegreeWeight d) m = (k,k))
    (hs : twoSupport i j m) : expAt i m + expAt j m = 2*k := by
  rw [weight_eq_sums] at hm
  have hL : ∑ l : Fin d, m (Sum.inl l) = m (Sum.inl i) + m (Sum.inl j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_eq_single j]
    · intro l hl hlj
      exact (hs l (Finset.ne_of_mem_erase hl) hlj).1
    · simp [Ne.symm hij]
  have hR : ∑ l : Fin d, m (Sum.inr l) = m (Sum.inr i) + m (Sum.inr j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_eq_single j]
    · intro l hl hlj
      exact (hs l (Finset.ne_of_mem_erase hl) hlj).2
    · simp [Ne.symm hij]
  rw [hL,hR] at hm
  have h₁ := congrArg Prod.fst hm
  have h₂ := congrArg Prod.snd hm
  unfold expAt
  omega

private theorem product_slice (i j : Fin d) (hij : i ≠ j) (x y : ℝ) (e : Fin d → ℕ) :
    (∏ l : Fin d, (raySlice i j (x : ℂ) (y : ℂ) l)^e l) =
      if ∀ l : Fin d, l ≠ i → l ≠ j → e l=0 then
        (x : ℂ)^(e i)*(y : ℂ)^(e j) else 0 := by
  classical
  split_ifs with h
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finset.prod_eq_single j]
    · simp [raySlice_apply, hij, Ne.symm hij]
    · intro l hl hlj
      rw [h l (Finset.ne_of_mem_erase hl) hlj, pow_zero]
    · simp [Ne.symm hij]
  · push Not at h
    obtain ⟨l,hli,hlj,he⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ l)
    simp [raySlice_apply,hli,hlj, zero_pow he]

private theorem eval_slice_monomial (i j : Fin d) (hij : i ≠ j) (x y : ℝ)
    (m : Variables d →₀ ℕ) (c : ℂ) :
    evaluateAt (fun l => raySlice i j (x : ℂ) (y : ℂ) l) (monomial m c) =
      @ite ℂ (twoSupport i j m) (Classical.propDecidable _) (c * (x : ℂ)^(expAt i m) * (y : ℂ)^(expAt j m)) 0 := by
  classical
  have hstar (l : Fin d) : star (raySlice i j (x : ℂ) (y : ℂ) l) =
      raySlice i j (x : ℂ) (y : ℂ) l := by
    simp only [raySlice_apply, star_add]
    split_ifs <;> simp
  unfold evaluateAt
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, hstar, product_slice i j hij]
  by_cases hs : twoSupport i j m
  · have h₁ : ∀ l : Fin d, l ≠ i → l ≠ j → m (Sum.inl l)=0 := fun l hi hj => (hs l hi hj).1
    have h₂ : ∀ l : Fin d, l ≠ i → l ≠ j → m (Sum.inr l)=0 := fun l hi hj => (hs l hi hj).2
    rw [ite_eq_left h₁, ite_eq_left h₂, ite_eq_left hs]
    simp only [expAt,pow_add]
    ring
  · unfold twoSupport at hs
    have hnot : ¬ ((∀ l : Fin d, l ≠ i → l ≠ j → m (Sum.inl l)=0) ∧
      (∀ l : Fin d, l ≠ i → l ≠ j → m (Sum.inr l)=0)) := by
      intro h
      exact hs (fun l hi hj => ⟨h.1 l hi hj,h.2 l hi hj⟩)
    rcases not_and_or.1 hnot with h₁ | h₂
    · simp [h₁, twoSupport, hs]
    · simp [h₂, twoSupport, hs]

private noncomputable def slicePolynomial (i j : Fin d) (f : Poly d) : Polynomial ℂ := by
  classical
  exact ∑ m ∈ f.support, if twoSupport i j m ∧ Even (expAt j m) then
    Polynomial.C (f.coeff m) * Polynomial.X^(expAt i m/2) *
      (1-Polynomial.X)^(expAt j m/2) else 0

private theorem slicePolynomial_degree (i j : Fin d) (hij : i ≠ j) (k : ℕ)
    (f : Bidegree d k k) : (slicePolynomial i j f).natDegree ≤ k := by
  classical
  unfold slicePolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  split_ifs with h
  · have hsum := twoSupport_exp_add hij (f.property (mem_support_iff.1 hm)) h.1
    have he : expAt i m / 2 + expAt j m / 2 ≤ k := by omega
    have hL : (Polynomial.C (f.val.coeff m) * Polynomial.X^(expAt i m/2)).natDegree ≤ expAt i m/2 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hR : ((1-Polynomial.X : Polynomial ℂ)^(expAt j m/2)).natDegree ≤ expAt j m/2 := by
      have hbase : (1-Polynomial.X : Polynomial ℂ).natDegree ≤ 1 :=
        Polynomial.natDegree_sub_le_of_le (m := 1) (n := 1) (by simp) (by simp)
      simpa using Polynomial.natDegree_pow_le_of_le (expAt j m/2) hbase
    exact (Polynomial.natDegree_mul_le_of_le hL hR).trans he
  · simp

private theorem slice_monomial_average (i j : Fin d) (hij : i ≠ j) (k : ℕ)
    (f : Bidegree d k k) (m : Variables d →₀ ℕ) (hm : m ∈ f.val.support)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (evaluateAt (fun l => raySlice i j (Real.sqrt t : ℂ) (Real.sqrt (1-t) : ℂ) l)
        (monomial m (f.val.coeff m)) +
      evaluateAt (fun l => raySlice i j (Real.sqrt t : ℂ) ((-Real.sqrt (1-t) : ℝ) : ℂ) l)
        (monomial m (f.val.coeff m))) / 2 =
    Polynomial.eval (t : ℂ) (@ite (Polynomial ℂ) (twoSupport i j m ∧ Even (expAt j m))
      (Classical.propDecidable _) (Polynomial.C (f.val.coeff m) * Polynomial.X^(expAt i m/2) *
        (1-Polynomial.X)^(expAt j m/2)) 0) := by
  classical
  rw [eval_slice_monomial i j hij, eval_slice_monomial i j hij]
  by_cases hs : twoSupport i j m
  · rw [ite_eq_left hs, ite_eq_left hs]
    have hsum := twoSupport_exp_add hij (f.property (mem_support_iff.1 hm)) hs
    by_cases he : Even (expAt j m)
    · rw [ite_eq_left ⟨hs,he⟩]
      have hi : expAt i m = 2*(expAt i m/2) := by
        obtain ⟨j',hj'⟩ := he
        omega
      have hj : expAt j m = 2*(expAt j m/2) := by
        obtain ⟨j',hj'⟩ := he
        omega
      have hX : ((Real.sqrt t : ℝ) : ℂ)^2 = (t : ℂ) := by
        exact_mod_cast Real.sq_sqrt ht.1
      have hY : ((Real.sqrt (1-t) : ℝ) : ℂ)^2 = 1-(t : ℂ) := by
        exact_mod_cast Real.sq_sqrt (sub_nonneg.2 ht.2)
      have hNeg : (((-Real.sqrt (1-t) : ℝ) : ℂ))^(expAt j m) =
          ((Real.sqrt (1-t) : ℝ) : ℂ)^(expAt j m) := by
        rw [Complex.ofReal_neg, he.neg_pow]
      rw [hNeg]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_sub, Polynomial.eval_one]
      conv_lhs => rw [hi, hj, pow_mul, pow_mul, hX, hY]
      ring
    · rw [ite_eq_right (fun h => he h.2)]
      have hodd : Odd (expAt j m) := Nat.not_even_iff_odd.1 he
      rw [Complex.ofReal_neg, hodd.neg_pow, Polynomial.eval_zero]
      ring
  · rw [ite_eq_right hs, ite_eq_right hs, ite_eq_right (fun h => hs h.1)]
    simp

private theorem slicePolynomial_eval (i j : Fin d) (hij : i ≠ j) (k : ℕ)
    (f : Bidegree d k k) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Polynomial.eval (t : ℂ) (slicePolynomial i j f) =
      (evaluateAt (fun l => raySlice i j (Real.sqrt t : ℂ) (Real.sqrt (1-t) : ℂ) l) f +
        evaluateAt (fun l => raySlice i j (Real.sqrt t : ℂ) ((-Real.sqrt (1-t) : ℝ) : ℂ) l) f) / 2 := by
  classical
  unfold slicePolynomial
  rw [Polynomial.eval_finsetSum]
  calc
    _ = ∑ m ∈ f.val.support,
          (evaluateAt (fun l => raySlice i j (Real.sqrt t : ℂ) (Real.sqrt (1-t) : ℂ) l)
              (monomial m (f.val.coeff m)) +
            evaluateAt (fun l => raySlice i j (Real.sqrt t : ℂ) ((-Real.sqrt (1-t) : ℝ) : ℂ) l)
              (monomial m (f.val.coeff m))) / 2 := by
      apply Finset.sum_congr rfl
      intro m hm
      have h := (slice_monomial_average i j hij k f m hm ht).symm
      by_cases hcase : twoSupport i j m ∧ Even (expAt j m)
      · rw [ite_eq_left hcase] at h ⊢
        exact h
      · rw [ite_eq_right hcase] at h ⊢
        exact h
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← map_sum, ← map_sum, ← f.val.as_sum]

private theorem rayInvariant_slice_average {i j : Fin d} (hij : i ≠ j)
    (F : ComplexWords d → ℂ) (hF : RayInvariant i F)
    (hPhase : ∀ c : ℂ, ‖c‖=1 → ∀ v, F (c • v) = F v)
    (v : ComplexWords d) (hv : ‖v‖=1) :
    let t := Complex.normSq (v i)
    F v = (F (raySlice i j (Real.sqrt t : ℂ) (Real.sqrt (1-t) : ℂ)) +
      F (raySlice i j (Real.sqrt t : ℂ) ((-Real.sqrt (1-t) : ℝ) : ℂ))) / 2 := by
  let t := Complex.normSq (v i)
  have ht : t ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨Complex.normSq_nonneg _, ?_⟩
    rw [← (norm_one_iff_unitSphere v).1 hv]
    exact Finset.single_le_sum (f := fun l => Complex.normSq (v l))
      (fun l _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  let vPlus := raySlice i j (Real.sqrt t : ℂ) (Real.sqrt (1-t) : ℂ)
  let vMinus := raySlice i j (Real.sqrt t : ℂ) ((-Real.sqrt (1-t) : ℝ) : ℂ)
  have hPlus : ‖vPlus‖=1 := by
    apply raySlice_unit hij
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt ht.1, Real.sq_sqrt (sub_nonneg.2 ht.2)]
    ring
  have hMinus : ‖vMinus‖=1 := by
    apply raySlice_unit hij
    rw [Complex.ofReal_neg, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt ht.1, Real.sq_sqrt (sub_nonneg.2 ht.2)]
    ring
  have hp : Complex.normSq (vPlus i) = t := by
    simp only [vPlus, raySlice_apply, ite_true, hij, ite_false, add_zero, Complex.normSq_ofReal]
    exact Real.mul_self_sqrt ht.1
  have hm : Complex.normSq (vMinus i) = t := by
    simp only [vMinus, raySlice_apply, ite_true, hij, ite_false, add_zero, Complex.normSq_ofReal]
    exact Real.mul_self_sqrt ht.1
  have hEqPlus := rayInvariant_eq_of_overlap hF hPhase hv hPlus hp.symm
  have hEqMinus := rayInvariant_eq_of_overlap hF hPhase hv hMinus hm.symm
  change F v = (F vPlus + F vMinus) / 2
  rw [← hEqPlus, ← hEqMinus]
  ring

/-- A balanced homogeneous invariant under a coordinate stabilizer restricts to a polynomial
in the squared absolute coordinate on the unit sphere. -/
theorem rayInvariant_exists_polynomial {i j : Fin d} (hij : i ≠ j) (k : ℕ)
    (f : Bidegree d k k)
    (hF : RayInvariant i (fun v => evaluateAt (fun l => v l) f)) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ k ∧ ∀ v : ComplexWords d, ‖v‖=1 →
      evaluateAt (fun l => v l) f = P.eval (Complex.normSq (v i) : ℂ) := by
  refine ⟨slicePolynomial i j f, slicePolynomial_degree i j hij k f, ?_⟩
  intro v hv
  have ht : Complex.normSq (v i) ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨Complex.normSq_nonneg _, ?_⟩
    rw [← (norm_one_iff_unitSphere v).1 hv]
    exact Finset.single_le_sum (f := fun l => Complex.normSq (v l))
      (fun l _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  exact (rayInvariant_slice_average hij (fun w => evaluateAt (fun l => w l) f) hF
    (fun c hc w => evaluateAt_euclidean_phase k f hc w) v hv).trans
    (slicePolynomial_eval i j hij k f ht).symm

end ReflectionHarmonics
