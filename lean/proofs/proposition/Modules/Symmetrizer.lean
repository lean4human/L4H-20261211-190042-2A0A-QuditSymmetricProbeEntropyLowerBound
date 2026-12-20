import Mathlib

open Matrix
open scoped BigOperators

namespace ReflectionEntropy

abbrev Word (d n : ℕ) := Fin n → Fin d

def permuteWord {d n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Word d n) where
  toFun w t := w (σ t)
  invFun w t := w (σ⁻¹ t)
  left_inv w := by ext t; simp
  right_inv w := by ext t; simp

theorem permuteWord_apply {d n : ℕ} (σ : Equiv.Perm (Fin n)) (w : Word d n) (t : Fin n) :
    permuteWord σ w t = w (σ t) := rfl

theorem permuteWord_inv {d n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permuteWord (d:=d) σ)⁻¹ = permuteWord σ⁻¹ := by
  ext w t
  rfl

theorem permuteWord_mul {d n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permuteWord (d:=d) σ * permuteWord τ = permuteWord (τ * σ) := by
  ext w t
  rfl

abbrev wordPermMatrix {d n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Word d n) (Word d n) ℂ :=
  (permuteWord σ).permMatrix ℂ

theorem wordPerm_mul {d n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    wordPermMatrix (d:=d) σ * wordPermMatrix τ = wordPermMatrix (σ * τ) := by
  rw [← Matrix.permMatrix_mul, permuteWord_mul]

theorem wordPerm_adjoint {d n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (wordPermMatrix (d:=d) σ)ᴴ = wordPermMatrix σ⁻¹ := by
  rw [Matrix.conjTranspose_permMatrix, permuteWord_inv]

noncomputable def symmetrizer (d n : ℕ) : Matrix (Word d n) (Word d n) ℂ :=
  ((n.factorial : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin n), wordPermMatrix σ

theorem symmetrizer_adjoint (d n : ℕ) : (symmetrizer d n)ᴴ = symmetrizer d n := by
  rw [symmetrizer, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp only [wordPerm_adjoint, star_inv₀, Complex.star_def, map_natCast]
  congr 1
  exact Equiv.sum_comp (Equiv.inv _) _

theorem symmetrizer_idempotent (d n : ℕ) : symmetrizer d n * symmetrizer d n = symmetrizer d n := by
  have hne : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hsum (σ : Equiv.Perm (Fin n)) :
      (∑ τ, wordPermMatrix (d:=d) (τ * σ)) = ∑ τ, wordPermMatrix τ :=
    Equiv.sum_comp (Equiv.mulRight σ) wordPermMatrix
  simp only [symmetrizer, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum,
    wordPerm_mul, hsum]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hne, one_smul]

def tensorWords {d : ℕ} (n : ℕ) (R : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Word d n) (Word d n) ℂ :=
  fun u v => ∏ t : Fin n, R (u t) (v t)

theorem tensor_words_perm {d n : ℕ} (σ : Equiv.Perm (Fin n))
    (R : Matrix (Fin d) (Fin d) ℂ) (u v : Word d n) :
    (tensorWords n R * wordPermMatrix σ : Matrix (Word d n) (Word d n) ℂ) u v =
      ∏ t : Fin n, R (u t) (v (σ⁻¹ t)) := by
  change ((tensorWords n R * (permuteWord σ).toPEquiv.toMatrix :
    Matrix (Word d n) (Word d n) ℂ) u v) = _
  rw [PEquiv.mul_toMatrix_toPEquiv]
  rfl

theorem tensor_mul_symmetrizer_apply {d n : ℕ}
    (R : Matrix (Fin d) (Fin d) ℂ) (u v : Word d n) :
    (tensorWords n R * symmetrizer d n) u v =
      (∑ σ : Equiv.Perm (Fin n), ∏ t : Fin n, R (u t) (v (σ t))) / (n.factorial : ℂ) := by
  simp only [symmetrizer, Matrix.mul_smul, Matrix.mul_sum, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul, tensor_words_perm]
  have hsum : (∑ σ : Equiv.Perm (Fin n), ∏ t : Fin n, R (u t) (v (σ⁻¹ t))) =
      ∑ σ : Equiv.Perm (Fin n), ∏ t : Fin n, R (u t) (v (σ t)) :=
    Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))
      (fun σ => ∏ t : Fin n, R (u t) (v (σ t)))
  rw [hsum]
  ring


end ReflectionEntropy
