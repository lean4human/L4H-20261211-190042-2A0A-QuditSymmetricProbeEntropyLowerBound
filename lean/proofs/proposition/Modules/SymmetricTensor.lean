import Symmetrizer

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

namespace ReflectionEntropy

theorem wordPerm_tensor {d n : ℕ} (σ : Equiv.Perm (Fin n))
    (R : Matrix (Fin d) (Fin d) ℂ) (u v : Word d n) :
    (wordPermMatrix σ * tensorWords n R : Matrix (Word d n) (Word d n) ℂ) u v =
      ∏ t : Fin n, R (u (σ t)) (v t) := by
  change (((permuteWord σ).toPEquiv.toMatrix * tensorWords n R :
    Matrix (Word d n) (Word d n) ℂ) u v) = _
  rw [PEquiv.toMatrix_toPEquiv_mul]
  rfl

theorem wordPerm_commutes_tensor {d n : ℕ} (σ : Equiv.Perm (Fin n))
    (R : Matrix (Fin d) (Fin d) ℂ) :
    wordPermMatrix σ * tensorWords n R = tensorWords n R * wordPermMatrix σ := by
  ext u v
  rw [wordPerm_tensor, tensor_words_perm]
  simpa using Equiv.prod_comp σ (fun t => R (u t) (v (σ⁻¹ t)))

theorem symmetrizer_commutes_tensor {d n : ℕ} (R : Matrix (Fin d) (Fin d) ℂ) :
    symmetrizer d n * tensorWords n R = tensorWords n R * symmetrizer d n := by
  simp only [symmetrizer, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum,
    wordPerm_commutes_tensor]

theorem tensorWords_map_mul {d n : ℕ} (R S : Matrix (Fin d) (Fin d) ℂ) :
    tensorWords n R * tensorWords n S = tensorWords n (R * S) := by
  ext u v
  change (∑ w : Word d n,
    (∏ t : Fin n, R (u t) (w t)) * (∏ t : Fin n, S (w t) (v t))) =
    ∏ t : Fin n, ∑ i : Fin d, R (u t) i * S i (v t)
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.prod_mul_distrib]

theorem tensorWords_map_adjoint {d n : ℕ} (R : Matrix (Fin d) (Fin d) ℂ) :
    (tensorWords n R)ᴴ = tensorWords n Rᴴ := by
  ext u v
  simp [tensorWords, Matrix.conjTranspose_apply]

theorem tensorWords_map_one (d n : ℕ) :
    tensorWords n (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  classical
  ext u v
  by_cases h : u=v
  · subst v
    simp [tensorWords]
  · have hex : ∃ t, u t ≠ v t := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    obtain ⟨t,ht⟩ := hex
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (Matrix.one_apply_ne ht)

theorem tensor_unitary_symm_gram {d n : ℕ} (R : Matrix (Fin d) (Fin d) ℂ)
    (hR : Rᴴ * R=1) :
    (tensorWords n R * symmetrizer d n)ᴴ * (tensorWords n R * symmetrizer d n) =
      symmetrizer d n := by
  rw [Matrix.conjTranspose_mul, symmetrizer_adjoint, Matrix.mul_assoc,
    ← Matrix.mul_assoc (tensorWords n R)ᴴ, tensorWords_map_adjoint,
    tensorWords_map_mul, hR, tensorWords_map_one, Matrix.one_mul, symmetrizer_idempotent]


end ReflectionEntropy
