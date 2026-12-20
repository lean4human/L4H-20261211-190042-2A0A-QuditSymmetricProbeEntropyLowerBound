import OccupationOrbits

open Matrix
open scoped BigOperators

namespace ReflectionEntropy

def occupationAt {d n : ℕ} (i : Fin d) (w : Word d n) : ℕ :=
  (Finset.univ.filter (fun j => w j=i)).card

theorem tensorWords_diagonal {d n : ℕ} (c : Fin d → ℂ) :
    tensorWords n (diagonal c) =
      diagonal fun w : Word d n => ∏ t : Fin n, c (w t) := by
  ext u v
  by_cases h : u=v
  · subst v
    simp [tensorWords]
  · have hne : ∃ t, u t ≠ v t := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    obtain ⟨t,ht⟩ := hne
    rw [Matrix.diagonal_apply_ne _ h]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (Matrix.diagonal_apply_ne _ ht)

theorem occupation_product_sign {d n : ℕ} (i : Fin d) (w : Word d n) :
    (∏ t : Fin n, if w t=i then (-1:ℂ) else 1) = (-1:ℂ) ^ occupationAt i w := by
  rw [← Finset.prod_filter, Finset.prod_const]
  rfl

theorem tensor_reflection_diagonal {d n : ℕ} (i : Fin d) :
    tensorWords n (diagonal fun j => if j=i then (-1:ℂ) else 1) =
      diagonal fun w : Word d n => (-1:ℂ) ^ occupationAt i w := by
  rw [tensorWords_diagonal]
  simp only [occupation_product_sign]

theorem basis_probe_occupation {d n : ℕ} (i : Fin d) (u v : Word d n) :
    (tensorWords n (diagonal fun j => if j=i then (-1:ℂ) else 1) *
      symmetrizer d n : Matrix (Word d n) (Word d n) ℂ) u v =
    (-1:ℂ) ^ occupationAt i u * symmetrizer d n u v := by
  rw [tensor_reflection_diagonal, Matrix.diagonal_mul]


end ReflectionEntropy
