import Bihomogeneous

open MvPolynomial

namespace ReflectionHarmonics

variable {d : ℕ}

theorem radius_mem_bidegree (d : ℕ) : radius d ∈ Bidegree d 1 1 := by
  apply Submodule.sum_mem
  intro i _
  have hz : (z i).IsWeightedHomogeneous (bidegreeWeight d) (1, 0) :=
    isWeightedHomogeneous_monomial _ _ _ (by rw [Finsupp.weight_single]; rfl)
  have hw : (w i).IsWeightedHomogeneous (bidegreeWeight d) (0, 1) :=
    isWeightedHomogeneous_monomial _ _ _ (by rw [Finsupp.weight_single]; rfl)
  exact hz.mul hw

theorem radius_pow_mul_mem_bidegree {p q : ℕ} {f : Poly d}
    (hf : f ∈ Bidegree d p q) (j : ℕ) :
    radius d ^ j * f ∈ Bidegree d (j + p) (j + q) := by
  have hr : (radius d).IsWeightedHomogeneous (bidegreeWeight d) (1, 1) :=
    radius_mem_bidegree d
  have hh := (hr.pow j).mul (show f.IsWeightedHomogeneous (bidegreeWeight d) (p, q) from hf)
  simpa using hh

theorem contract_mem_bidegree {p q : ℕ} {f : Poly d}
    (hf : f ∈ Bidegree d (p + 1) (q + 1)) :
    contract d f ∈ Bidegree d p q := by
  rw [contract_apply]
  apply Submodule.sum_mem
  intro i _ m h
  change (pderiv (Sum.inl i) (pderiv (Sum.inr i) f)).coeff m ≠ 0 at h
  rw [coeff_pderiv, coeff_pderiv] at h
  have hh := hf (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  rw [map_add, map_add, Finsupp.weight_single, Finsupp.weight_single] at hh
  change (Finsupp.weight (bidegreeWeight d) m + (1, 0) + (0, 1)) = (p + 1, q + 1) at hh
  exact Prod.ext (by simpa using congrArg Prod.fst hh) (by simpa using congrArg Prod.snd hh)

theorem contract_eq_zero_of_bidegree_zero {q : ℕ} {f : Poly d}
    (hf : f ∈ Bidegree d 0 q) : contract d f = 0 := by
  rw [contract_apply]
  apply Finset.sum_eq_zero
  intro i _
  ext m
  change (pderiv (Sum.inl i) (pderiv (Sum.inr i) f)).coeff m = 0
  rw [coeff_pderiv, coeff_pderiv]
  by_contra h
  have hh := hf (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  rw [map_add, map_add, Finsupp.weight_single, Finsupp.weight_single] at hh
  change (Finsupp.weight (bidegreeWeight d) m + (1, 0) + (0, 1)) = (0, q) at hh
  have hfst := congrArg Prod.fst hh
  simp at hfst

/-- Radial powers of a harmonic vector give the exact lowering coefficient.
The exponent on the right is the number of radial factors left after contraction. -/
theorem contract_radius_pow_succ_of_harmonic {p q : ℕ} {h : Poly d}
    (hh : h ∈ Bidegree d p q) (hΔ : contract d h = 0) (j : ℕ) :
    contract d (radius d ^ (j + 1) * h) =
      ((j + 1) * (d + p + q + j)) • (radius d ^ j * h) := by
  induction j with
  | zero =>
    simp [hΔ, contract_radius_mul_of_bidegree hh]
  | succ j ih =>
    rw [pow_succ', mul_assoc, contract_radius_mul_of_bidegree (radius_pow_mul_mem_bidegree hh (j + 1)), ih]
    simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_one, pow_succ]
    ring

/-- Contraction coefficient for one extra radial factor above total bidegree `(n,n)`. -/
def loweringFactor (d n : ℕ) (i : Fin (n + 1)) : ℕ :=
  (i.val + 1) * (d + (n - i.val) + (n - i.val) + i.val)

theorem loweringFactor_ne_zero (hd : 0 < d) {n : ℕ} (i : Fin (n + 1)) :
    (loweringFactor d n i : ℂ) ≠ 0 := by
  have h : 0 < loweringFactor d n i := by
    unfold loweringFactor
    positivity
  exact_mod_cast h.ne'

private theorem contract_radial_sum {n : ℕ} {h : Fin (n + 2) → Poly d}
    (hh : ∀ i, h i ∈ Bidegree d (n + 1 - i.val) (n + 1 - i.val) ∧ contract d (h i) = 0) :
    contract d (∑ i : Fin (n + 2), radius d ^ i.val * h i) =
      ∑ i : Fin (n + 1), radius d ^ i.val * (loweringFactor d n i : ℂ) • h i.succ := by
  rw [Fin.sum_univ_succ, map_add, map_sum]
  simp only [Fin.val_zero, pow_zero, one_mul, (hh 0).2, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  have hi := hh i.succ
  simp only [Fin.val_succ, Nat.add_sub_add_right] at hi
  change contract d (radius d ^ (i.val + 1) * h i.succ) = _
  rw [contract_radius_pow_succ_of_harmonic hi.1 hi.2, ← Nat.cast_smul_eq_nsmul ℂ,
    Algebra.mul_smul_comm]
  rfl

/-- Every balanced bihomogeneous polynomial has a unique Fischer expansion.
The index is the number of radial factors in a summand. -/
theorem fischer_decomposition (hd : 0 < d) {n : ℕ} {f : Poly d}
    (hf : f ∈ Bidegree d n n) :
    ∃! h : Fin (n + 1) → Poly d,
      (∀ i, h i ∈ Bidegree d (n - i.val) (n - i.val) ∧ contract d (h i) = 0) ∧
      f = ∑ i : Fin (n + 1), radius d ^ i.val * h i := by
  induction n generalizing f with
  | zero =>
    refine ⟨fun _ => f, ⟨fun _ => ⟨by simpa using hf, contract_eq_zero_of_bidegree_zero hf⟩, ?_⟩, ?_⟩
    · simp
    · intro g hg
      funext i
      have hi : i = 0 := Fin.eq_of_val_eq (by have := i.isLt; omega)
      subst i
      simpa using hg.2.symm
  | succ n ih =>
    obtain ⟨g, ⟨hg, hsum⟩, huniq⟩ := ih (contract_mem_bidegree hf)
    let tail (i : Fin (n + 1)) : Poly d := (loweringFactor d n i : ℂ)⁻¹ • g i
    let radial : Poly d := ∑ i : Fin (n + 1), radius d ^ (i.val + 1) * tail i
    have htail (i : Fin (n + 1)) :
        tail i ∈ Bidegree d (n - i.val) (n - i.val) ∧ contract d (tail i) = 0 :=
      ⟨Submodule.smul_mem _ _ (hg i).1, by simp [tail, (hg i).2]⟩
    have hradial : radial ∈ Bidegree d (n + 1) (n + 1) := by
      apply Submodule.sum_mem
      intro i _
      have hn : i.val + 1 + (n - i.val) = n + 1 := by have := i.isLt; omega
      simpa only [hn] using radius_pow_mul_mem_bidegree (htail i).1 (i.val + 1)
    have hcontract : contract d radial = contract d f := by
      rw [hsum]
      unfold radial
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [contract_radius_pow_succ_of_harmonic (htail i).1 (htail i).2,
        ← Nat.cast_smul_eq_nsmul ℂ, Algebra.mul_smul_comm]
      change (loweringFactor d n i : ℂ) •
        ((loweringFactor d n i : ℂ)⁻¹ • (radius d ^ i.val * g i)) = _
      rw [smul_smul, mul_inv_cancel₀ (loweringFactor_ne_zero hd i), one_smul]
    let h : Fin (n + 2) → Poly d := Fin.cons (f - radial) tail
    have hs : f = ∑ i : Fin (n + 2), radius d ^ i.val * h i := by
      rw [Fin.sum_univ_succ]
      simp [h, radial]
    refine ⟨h, ⟨?_, hs⟩, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [h, map_sub, hcontract] using Submodule.sub_mem _ hf hradial
      · simpa [h, Nat.add_sub_add_right] using htail j
    · intro k hk
      let scaled (i : Fin (n + 1)) : Poly d := (loweringFactor d n i : ℂ) • k i.succ
      have hscaled : scaled = g := by
        apply huniq
        constructor
        · intro i
          have hi := hk.1 i.succ
          simp only [Fin.val_succ, Nat.add_sub_add_right] at hi
          exact ⟨Submodule.smul_mem _ _ hi.1, by simp [scaled, hi.2]⟩
        · exact (congrArg (contract d) hk.2).trans (contract_radial_sum hk.1)
      have heq (i : Fin (n + 1)) : k i.succ = tail i := by
        have hi := congrFun hscaled i
        change (loweringFactor d n i : ℂ) • k i.succ = g i at hi
        change k i.succ = (loweringFactor d n i : ℂ)⁻¹ • g i
        rw [← hi, smul_smul, inv_mul_cancel₀ (loweringFactor_ne_zero hd i), one_smul]
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · have hhead := hk.2
        rw [Fin.sum_univ_succ] at hhead
        simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, heq] at hhead
        change k 0 = f - radial
        rw [hhead]
        exact (add_sub_cancel_right _ _).symm
      · simpa [h] using heq j


end ReflectionHarmonics
