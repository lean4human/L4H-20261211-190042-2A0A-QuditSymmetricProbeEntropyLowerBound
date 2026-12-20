import SymmetricTensor

open Matrix
open scoped BigOperators

namespace ReflectionEntropy

local instance wordCoordinateAction (d n : ℕ) :
    MulAction (Equiv.Perm (Fin n)) (Word d n) where
  smul σ w := permuteWord σ⁻¹ w
  one_smul w := by ext t; rfl
  mul_smul σ τ w := by ext t; rfl

def wordOccupation {d n : ℕ} (w : Word d n) : Sym (Fin d) n :=
  ⟨(List.ofFn w : Multiset (Fin d)), by simp⟩

theorem wordOccupation_smul {d n : ℕ} (σ : Equiv.Perm (Fin n)) (w : Word d n) :
    wordOccupation (σ • w) = wordOccupation w := by
  apply Subtype.ext
  exact Multiset.coe_eq_coe.mpr ((σ⁻¹).ofFn_comp_perm w)

theorem wordOccupation_surjective {d n : ℕ} :
    Function.Surjective (wordOccupation (d:=d) (n:=n)) := by
  intro s
  let xs := (s : Multiset (Fin d)).toList
  have hxs : xs.length = n := by simp [xs]
  let w : Word d n := fun i => xs.get (Fin.cast hxs.symm i)
  refine ⟨w, Subtype.ext ?_⟩
  change (List.ofFn w : Multiset (Fin d)) = (s : Multiset (Fin d))
  have hlist : List.ofFn w = xs := by
    apply List.ext_getElem
    · simp [hxs]
    · intro i hi hi'
      simp [w, List.get_eq_getElem]
  rw [hlist]
  exact Multiset.coe_toList _

theorem wordOccupation_same_orbit {d n : ℕ} {w v : Word d n} (h : wordOccupation w = wordOccupation v) :
    MulAction.orbitRel (Equiv.Perm (Fin n)) (Word d n) w v := by
  have hp : List.Perm (List.ofFn w) (List.ofFn v) :=
    Multiset.coe_eq_coe.mp (congrArg Subtype.val h)
  let σ := Tuple.sort w
  let τ := Tuple.sort v
  have hs : w ∘ σ = v ∘ τ := by
    apply List.ofFn_injective
    have hp' := ((σ.ofFn_comp_perm w).trans hp).trans (τ.ofFn_comp_perm v).symm
    exact hp'.eq_of_pairwise' (Tuple.monotone_sort w).sortedLE_ofFn.pairwise
      (Tuple.monotone_sort v).sortedLE_ofFn.pairwise
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  use (σ.symm.trans τ).symm
  funext i
  change v (((σ.symm.trans τ).symm)⁻¹ i) = w i
  simpa [σ, τ] using (congrFun hs (σ.symm i)).symm

noncomputable def occupationEquivOrbits (d n : ℕ) :
    MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (Word d n) ≃ Sym (Fin d) n :=
  Equiv.ofBijective (Quotient.lift wordOccupation (by
    intro w v h
    obtain ⟨σ,hσ⟩ := MulAction.mem_orbit_iff.mp h
    subst w
    exact wordOccupation_smul σ v)) (by
    constructor
    · intro x y
      refine Quotient.inductionOn₂ x y ?_
      intro w v h
      exact Quotient.sound (wordOccupation_same_orbit h)
    · intro s
      obtain ⟨w,hw⟩ := wordOccupation_surjective (d:=d) (n:=n) s
      exact ⟨Quotient.mk'' w,hw⟩)

theorem word_perm_trace_eq_fixed {d n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (wordPermMatrix (d:=d) σ).trace =
      (Fintype.card (MulAction.fixedBy (Word d n) σ⁻¹) : ℂ) := by
  classical
  change ((permuteWord σ).permMatrix ℂ).trace = _
  rw [Matrix.trace_permutation, Set.fintypeCard_eq_ncard]
  rfl

theorem symmetrizer_trace {d n : ℕ} (hd : 0 < d) :
    (symmetrizer d n).trace = (Nat.choose (n+d-1) (d-1) : ℂ) := by
  classical
  let Ω := MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (Word d n)
  let : Fintype Ω := Fintype.ofEquiv (Sym (Fin d) n) (occupationEquivOrbits d n).symm
  have hbur := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Equiv.Perm (Fin n)) (Word d n)
  have hcard : Fintype.card Ω = Nat.choose (n+d-1) (d-1) := by
    rw [Fintype.card_congr (occupationEquivOrbits d n), Sym.card_sym_eq_choose,
      Fintype.card_fin, add_comm d n]
    have hchoose := Nat.choose_symm (n := n + d - 1) (k := n) (by omega)
    rw [show n+d-1-n=d-1 by omega] at hchoose
    exact hchoose.symm
  have hc : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hinv :
      (∑ σ : Equiv.Perm (Fin n), Fintype.card (MulAction.fixedBy (Word d n) σ⁻¹)) =
        ∑ σ : Equiv.Perm (Fin n), Fintype.card (MulAction.fixedBy (Word d n) σ) :=
    Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))
      (fun σ => Fintype.card (MulAction.fixedBy (Word d n) σ))
  rw [symmetrizer, Matrix.trace_smul, Matrix.trace_sum]
  simp only [word_perm_trace_eq_fixed, smul_eq_mul]
  rw [← Nat.cast_sum, hinv, hbur, hcard, Fintype.card_perm, Fintype.card_fin, Nat.cast_mul]
  field_simp


end ReflectionEntropy
