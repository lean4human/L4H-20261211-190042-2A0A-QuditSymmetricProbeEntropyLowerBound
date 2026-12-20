import OccupationSymbols

open MvPolynomial

namespace ReflectionHarmonics

variable {d : ℕ}

/-- Squared norm of an unnormalized monomial in the Fischer inner product. -/
noncomputable def exponentFactorial (m : Variables d →₀ ℕ) : ℂ :=
  ∏ i, ((m i).factorial : ℂ)

theorem exponentFactorial_add_single (m : Variables d →₀ ℕ) (i : Variables d) :
    exponentFactorial (m + Finsupp.single i 1) = (m i + 1 : ℂ) * exponentFactorial m := by
  classical
  unfold exponentFactorial
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (fun j => ((m j).factorial : ℂ)) (Finset.mem_univ i)]
  have he : (∏ j ∈ Finset.univ.erase i, ((((m + Finsupp.single i 1 : Variables d →₀ ℕ) j).factorial) : ℂ)) =
      ∏ j ∈ Finset.univ.erase i, ((m j).factorial : ℂ) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
  rw [he]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  ring

/-- Coefficient pairing, conjugate-linear in its first argument. -/
noncomputable def fischerPair (f g : Poly d) : ℂ :=
  f.coeff.sum (fun m c => star c * g.coeff m * exponentFactorial m)

theorem fischerPair_monomial (m : Variables d →₀ ℕ) (c : ℂ) (g : Poly d) :
    fischerPair (monomial m c) g = star c * g.coeff m * exponentFactorial m := by
  unfold fischerPair
  exact sum_monomial_eq (by simp)

theorem fischerPair_add_left (f h g : Poly d) :
    fischerPair (f + h) g = fischerPair f g + fischerPair h g := by
  unfold fischerPair
  change (f.coeff + h.coeff).sum _ = _
  apply Finsupp.sum_add_index'
  · simp
  · intro m a b
    simp [add_mul]

theorem fischerPair_add_right (f g h : Poly d) :
    fischerPair f (g + h) = fischerPair f g + fischerPair f h := by
  simp [fischerPair, Finsupp.sum, mul_add, add_mul, Finset.sum_add_distrib]

theorem fischerPair_sum_left {ι : Type*} (s : Finset ι) (f : ι → Poly d) (g : Poly d) :
    fischerPair (∑ i ∈ s, f i) g = ∑ i ∈ s, fischerPair (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fischerPair]
  | insert a s ha ih => simp [ha, fischerPair_add_left, ih]

theorem fischerPair_sum_right {ι : Type*} (s : Finset ι) (f : Poly d) (g : ι → Poly d) :
    fischerPair f (∑ i ∈ s, g i) = ∑ i ∈ s, fischerPair f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fischerPair, Finsupp.sum]
  | insert a s ha ih => simp [ha, fischerPair_add_right, ih]

theorem fischerPair_X_left (i : Variables d) (f g : Poly d) :
    fischerPair (X i * f) g = fischerPair f (pderiv i g) := by
  induction f using MvPolynomial.induction_on' with
  | add f h hf hh => simp [mul_add, fischerPair_add_left, hf, hh]
  | monomial m c =>
    rw [X, monomial_mul_monomial, one_mul, add_comm (Finsupp.single i 1),
      fischerPair_monomial, fischerPair_monomial, coeff_pderiv, exponentFactorial_add_single]
    ring

theorem fischerPair_X_right (i : Variables d) (f g : Poly d) :
    fischerPair f (X i * g) = fischerPair (pderiv i f) g := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add f h hf hh => simp [map_add, fischerPair_add_left, hf, hh]
  | monomial m c =>
    rw [fischerPair_monomial, coeff_X_mul', pderiv_monomial, fischerPair_monomial]
    by_cases hi : m i = 0
    · simp [hi, Finsupp.mem_support_iff]
    · have hmem : i ∈ m.support := Finsupp.mem_support_iff.mpr hi
      have hs : (m - Finsupp.single i 1) + Finsupp.single i 1 = m :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hi))
      have hmNat : (m - Finsupp.single i 1 : Variables d →₀ ℕ) i + 1 = m i := by
        simpa using congrArg (fun n : Variables d →₀ ℕ => n i) hs
      have hm : ((m - Finsupp.single i 1 : Variables d →₀ ℕ) i : ℂ) + 1 = (m i : ℂ) := by
        exact_mod_cast hmNat
      have hw : exponentFactorial m =
          (m i : ℂ) * exponentFactorial (m - Finsupp.single i 1) := by
        exact (congrArg exponentFactorial hs).symm.trans
          ((exponentFactorial_add_single _ _).trans (by rw [hm]))
      simp only [ite_eq_left hmem, hw, star_mul, star_natCast]
      ring

theorem fischerPair_radius_left (f g : Poly d) :
    fischerPair (radius d * f) g = fischerPair f (contract d g) := by
  simp only [radius, Finset.sum_mul, mul_assoc, fischerPair_sum_left, contract_apply,
    fischerPair_sum_right, z, w, fischerPair_X_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [pderiv_comm]

theorem fischerPair_radius_right (f g : Poly d) :
    fischerPair f (radius d * g) = fischerPair (contract d f) g := by
  simp only [radius, Finset.sum_mul, mul_assoc, fischerPair_sum_right, contract_apply,
    fischerPair_sum_left, z, w, fischerPair_X_right]
  apply Finset.sum_congr rfl
  intro i _
  rw [pderiv_comm]


end ReflectionHarmonics
