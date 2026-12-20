import OccupationCount

open Matrix
open scoped BigOperators

namespace ReflectionEntropy

local instance (d n : ℕ) : MulAction (Equiv.Perm (Fin n)) (Word d n) := wordCoordinateAction d n

noncomputable def occupationMultiplicity {d n : ℕ} (s : Sym (Fin d) n) : ℕ :=
  (Finset.univ.filter (fun v : Word d n => wordOccupation v = s)).card

theorem occupationMultiplicity_pos {d n : ℕ} (s : Sym (Fin d) n) :
    0 < occupationMultiplicity s := by
  obtain ⟨u,hu⟩ := wordOccupation_surjective s
  exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩

private theorem permMatrix_word_apply {d n : ℕ} (σ : Equiv.Perm (Fin n)) (u v : Word d n) :
    wordPermMatrix σ u v = if permuteWord σ u = v then 1 else 0 := by
  simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

theorem symmetrizer_row_sum {d n : ℕ} (u : Word d n) :
    ∑ v : Word d n, symmetrizer d n u v = 1 := by
  classical
  simp only [symmetrizer, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [Fintype.card_perm, show (n.factorial:ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero n]

theorem symmetrizer_column_const {d n : ℕ} (u v w : Word d n)
    (h : wordOccupation v = wordOccupation w) :
    symmetrizer d n u v = symmetrizer d n u w := by
  have horbit := wordOccupation_same_orbit h
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at horbit
  obtain ⟨σ,hσ⟩ := horbit
  have hs : permuteWord σ⁻¹ w = v := hσ
  simp only [symmetrizer, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, permMatrix_word_apply]
  congr 1
  calc
    _ = ∑ τ : Equiv.Perm (Fin n), if permuteWord (τ * σ⁻¹) u = v then (1:ℂ) else 0 :=
      (Equiv.sum_comp (Equiv.mulRight σ⁻¹)
        (fun τ => if permuteWord τ u = v then (1:ℂ) else 0)).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun τ _ => ?_
      have hrew : permuteWord (τ * σ⁻¹) u = permuteWord σ⁻¹ (permuteWord τ u) := by
        funext i
        rfl
      rw [hrew, ← hs]
      simp only [(permuteWord σ⁻¹).injective.eq_iff]

theorem symmetrizer_apply_zero_of_occupation_ne {d n : ℕ} (u v : Word d n)
    (h : wordOccupation u ≠ wordOccupation v) :
    symmetrizer d n u v = 0 := by
  simp only [symmetrizer, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    permMatrix_word_apply]
  rw [Finset.sum_eq_zero, mul_zero]
  intro σ _
  apply ite_eq_right
  intro hs
  have he : wordOccupation (permuteWord σ u) = wordOccupation u :=
    wordOccupation_smul σ⁻¹ u
  rw [hs] at he
  exact h he.symm

theorem symmetrizer_apply_occupation {d n : ℕ} (u v : Word d n) :
    symmetrizer d n u v = if wordOccupation u = wordOccupation v then
      (occupationMultiplicity (wordOccupation u) : ℂ)⁻¹ else 0 := by
  classical
  split_ifs with h
  · rw [symmetrizer_column_const u v u h.symm]
    have hrow := symmetrizer_row_sum u
    rw [← Finset.sum_filter_of_ne (p := fun w => wordOccupation w = wordOccupation u) (by
      intro w _ hn
      by_contra hne
      exact hn (symmetrizer_apply_zero_of_occupation_ne u w (Ne.symm hne)))] at hrow
    have hconst : ∀ w ∈ Finset.univ.filter (fun w : Word d n => wordOccupation w = wordOccupation u),
        symmetrizer d n u w = symmetrizer d n u u := fun w hw =>
      symmetrizer_column_const u w u (Finset.mem_filter.mp hw).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul] at hrow
    change (occupationMultiplicity (wordOccupation u) : ℂ) * symmetrizer d n u u = 1 at hrow
    exact eq_inv_of_mul_eq_one_right hrow
  · exact symmetrizer_apply_zero_of_occupation_ne u v h


end ReflectionEntropy
