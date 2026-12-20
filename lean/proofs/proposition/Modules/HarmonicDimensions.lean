import OccupationSymbols
import Fischer
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace ReflectionHarmonics

variable {d : ℕ}

/-- Contraction between successive balanced bidegrees. -/
noncomputable def balancedContract (d n : ℕ) : Bidegree d (n + 1) (n + 1) →ₗ[ℂ] Bidegree d n n :=
  ((contract d).comp (Bidegree d (n + 1) (n + 1)).subtype).codRestrict
    _ (fun f => contract_mem_bidegree f.property)

theorem balancedContract_surjective (hd : 0 < d) (n : ℕ) :
    Function.Surjective (balancedContract d n) := by
  intro f
  obtain ⟨g, ⟨hg, hsum⟩, _⟩ := fischer_decomposition hd f.property
  let factor (i : Fin (n + 1)) : ℂ := loweringFactor d n i
  let lift (i : Fin (n + 1)) : Poly d := (factor i)⁻¹ • (radius d ^ (i.val + 1) * g i)
  have hLift (i : Fin (n + 1)) : lift i ∈ Bidegree d (n + 1) (n + 1) := by
    apply Submodule.smul_mem
    have hn : i.val + 1 + (n - i.val) = n + 1 := by have := i.isLt; omega
    simpa only [hn] using radius_pow_mul_mem_bidegree (hg i).1 (i.val + 1)
  refine ⟨⟨∑ i, lift i, Submodule.sum_mem _ (fun i _ => hLift i)⟩, Subtype.ext ?_⟩
  change contract d (∑ i, lift i) = (f : Poly d)
  rw [map_sum, hsum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show lift i = (factor i)⁻¹ • (radius d ^ (i.val + 1) * g i) from rfl, map_smul,
    contract_radius_pow_succ_of_harmonic (hg i).1 (hg i).2,
    ← Nat.cast_smul_eq_nsmul ℂ]
  change (factor i)⁻¹ • (factor i • _) = _
  rw [smul_smul, inv_mul_cancel₀ (loweringFactor_ne_zero hd i), one_smul]

theorem finrank_bidegree (d p q : ℕ) :
    Module.finrank ℂ (Bidegree d p q) = Nat.choose (p + d - 1) p * Nat.choose (q + d - 1) q := by
  rw [← (occupationSymbol d p q).finrank_eq, Module.finrank_pi, Fintype.card_prod,
    Sym.card_sym_eq_choose, Sym.card_sym_eq_choose, Fintype.card_fin, add_comm d p, add_comm d q]

/-- The dimension of the harmonic component at bidegree `(n+1,n+1)`. -/
theorem finrank_harmonic_succ (hd : 0 < d) (n : ℕ) :
    Module.finrank ℂ (LinearMap.ker (balancedContract d n)) =
      (Nat.choose (n + 1 + d - 1) (n + 1)) ^ 2 - (Nat.choose (n + d - 1) n) ^ 2 := by
  let : Module.Finite ℂ (Bidegree d (n + 1) (n + 1)) :=
    Module.Finite.of_surjective (occupationSymbol d (n + 1) (n + 1)).toLinearMap
      (occupationSymbol d (n + 1) (n + 1)).surjective
  have h := (balancedContract d n).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (balancedContract_surjective hd n), finrank_top,
    finrank_bidegree, finrank_bidegree, ← pow_two, ← pow_two] at h
  omega

theorem finrank_bidegree_zero (d : ℕ) : Module.finrank ℂ (Bidegree d 0 0) = 1 := by
  simp [finrank_bidegree]

/-- A harmonic polynomial divisible by the radius inside the balanced degree is zero. -/
theorem harmonic_radial_eq_zero (hd : 0 < d) {n : ℕ} {g : Poly d}
    (hg : g ∈ Bidegree d n n) (hΔ : contract d (radius d * g) = 0) : g = 0 := by
  obtain ⟨h, ⟨hh, hsum⟩, _⟩ := fischer_decomposition hd hg
  have hzero : ∀ i : Fin (n + 1), h i = 0 := by
    have hscaled := fischer_decomposition hd (f := 0) (n := n) (Submodule.zero_mem _)
    obtain ⟨z, _, hz⟩ := hscaled
    let a (i : Fin (n + 1)) : ℂ := loweringFactor d n i
    have hA : (fun i => a i • h i) = z := by
      apply hz
      refine ⟨fun i => ⟨Submodule.smul_mem _ _ (hh i).1, by simp [(hh i).2]⟩, ?_⟩
      rw [← hΔ, hsum, Finset.mul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc, ← pow_succ',
        contract_radius_pow_succ_of_harmonic (hh i).1 (hh i).2,
        ← Nat.cast_smul_eq_nsmul ℂ, Algebra.mul_smul_comm]
      rfl
    have hZ : (fun _ => 0) = z :=
      hz (fun _ => 0) ⟨fun _ => ⟨Submodule.zero_mem _, map_zero _⟩, by simp⟩
    intro i
    have he := congrFun (hA.trans hZ.symm) i
    exact (smul_eq_zero.mp he).resolve_left (loweringFactor_ne_zero hd i)
  simp [hsum, hzero]

/-- Each balanced-degree coset modulo the radial image has a unique harmonic representative. -/
theorem existsUnique_harmonic_mod_radius (hd : 0 < d) {n : ℕ} {f : Poly d}
    (hf : f ∈ Bidegree d (n + 1) (n + 1)) :
    ∃! h : Poly d, h ∈ Bidegree d (n + 1) (n + 1) ∧ contract d h = 0 ∧
      ∃ g : Bidegree d n n, f = h + radius d * (g : Poly d) := by
  obtain ⟨h, ⟨hh, hsum⟩, _⟩ := fischer_decomposition hd hf
  let g : Poly d := ∑ i : Fin (n + 1), radius d ^ i.val * h i.succ
  have hg : g ∈ Bidegree d n n := by
    apply Submodule.sum_mem
    intro i _
    have hi := (hh i.succ).1
    simp only [Fin.val_succ, Nat.add_sub_add_right] at hi
    have hn : i.val + (n - i.val) = n := Nat.add_sub_cancel' (Nat.le_of_lt_succ i.isLt)
    simpa only [hn] using radius_pow_mul_mem_bidegree hi i.val
  have hfg : f = h 0 + radius d * g := by
    rw [hsum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, g, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ', mul_assoc]
  have hh0 : h 0 ∈ Bidegree d (n + 1) (n + 1) := by simpa using (hh 0).1
  refine ⟨h 0, ⟨hh0, (hh 0).2, ⟨⟨g, hg⟩, hfg⟩⟩, ?_⟩
  rintro k ⟨_, hk, g', hfg'⟩
  have hdiff : k - h 0 = radius d * (g - (g' : Poly d)) := by
    rw [mul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr
      (hfg'.symm.trans (hfg.trans (add_comm _ _)))
  have hcon : contract d (radius d * (g - (g' : Poly d))) = 0 := by
    rw [← hdiff, map_sub, hk, (hh 0).2, sub_self]
  have he := harmonic_radial_eq_zero hd (Submodule.sub_mem _ hg g'.property) hcon
  rw [he, mul_zero] at hdiff
  exact sub_eq_zero.mp hdiff


end ReflectionHarmonics
