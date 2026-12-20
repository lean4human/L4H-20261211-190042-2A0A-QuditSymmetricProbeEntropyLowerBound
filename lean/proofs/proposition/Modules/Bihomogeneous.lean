import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

open MvPolynomial

namespace ReflectionHarmonics

variable {d : ℕ}

abbrev Variables (d : ℕ) := Fin d ⊕ Fin d
abbrev Poly (d : ℕ) := MvPolynomial (Variables d) ℂ

/-- The two halves count holomorphic and antiholomorphic degree, respectively. -/
def bidegreeWeight (d : ℕ) : Variables d → ℕ × ℕ :=
  Sum.elim (fun _ => (1, 0)) (fun _ => (0, 1))

abbrev Bidegree (d p q : ℕ) : Submodule ℂ (Poly d) :=
  weightedHomogeneousSubmodule ℂ (bidegreeWeight d) (p, q)

noncomputable def z (i : Fin d) : Poly d := X (Sum.inl i)
noncomputable def w (i : Fin d) : Poly d := X (Sum.inr i)

noncomputable def radius (d : ℕ) : Poly d := ∑ i, z i * w i

/-- One quarter of the real Laplacian after setting `w = conj z`. -/
noncomputable def contract (d : ℕ) : Poly d →ₗ[ℂ] Poly d :=
  ∑ i : Fin d, (pderiv (R := ℂ) (Sum.inl i)).toLinearMap.comp
    (pderiv (R := ℂ) (Sum.inr i)).toLinearMap

theorem contract_apply (f : Poly d) :
    contract d f = ∑ i : Fin d, pderiv (Sum.inl i) (pderiv (Sum.inr i) f) := by
  simp [contract, LinearMap.sum_apply]

theorem weight_eq_sums (m : Variables d →₀ ℕ) :
    Finsupp.weight (bidegreeWeight d) m =
      ((∑ i : Fin d, m (Sum.inl i)), ∑ i : Fin d, m (Sum.inr i)) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type]
  ext <;> simp [bidegreeWeight, Prod.fst_sum, Prod.snd_sum]

theorem euler_monomial (m : Variables d →₀ ℕ) (c : ℂ) :
    (∑ i : Fin d, (z i * pderiv (Sum.inl i) (monomial m c) +
      w i * pderiv (Sum.inr i) (monomial m c))) =
      ((Finsupp.weight (bidegreeWeight d) m).1 +
        (Finsupp.weight (bidegreeWeight d) m).2) • monomial m c := by
  simp only [z, w, X_mul_pderiv_monomial, Finset.sum_add_distrib, ← Finset.sum_smul,
    ← add_smul, weight_eq_sums]

theorem euler_bidegree {p q : ℕ} {f : Poly d} (hf : f ∈ Bidegree d p q) :
    (∑ i : Fin d, (z i * pderiv (Sum.inl i) f + w i * pderiv (Sum.inr i) f)) =
      (p + q) • f := by
  classical
  let E : Poly d →ₗ[ℂ] Poly d := ∑ i : Fin d, (
    (Algebra.lmul ℂ (Poly d) (z i)).comp (pderiv (Sum.inl i)).toLinearMap +
      (Algebra.lmul ℂ (Poly d) (w i)).comp (pderiv (Sum.inr i)).toLinearMap)
  have hE (g : Poly d) : E g =
      ∑ i : Fin d, (z i * pderiv (Sum.inl i) g + w i * pderiv (Sum.inr i) g) := by
    simp [E, LinearMap.sum_apply]
  rw [← hE, f.as_sum, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hw := hf (mem_support_iff.mp hm)
  rw [hE, euler_monomial, hw]

theorem pderiv_radius_inl (i : Fin d) :
    pderiv (Sum.inl i) (radius d) = w i := by
  classical
  rw [radius, map_sum]
  simp [z, w, pderiv_X, Pi.single_apply, eq_comm]

theorem pderiv_radius_inr (i : Fin d) :
    pderiv (Sum.inr i) (radius d) = z i := by
  classical
  rw [radius, map_sum]
  simp [z, w, pderiv_X, Pi.single_apply, eq_comm]

theorem contract_radius_mul (f : Poly d) :
    contract d (radius d * f) =
      radius d * contract d f + d • f +
        ∑ i : Fin d, (z i * pderiv (Sum.inl i) f + w i * pderiv (Sum.inr i) f) := by
  simp only [contract_apply, Finset.mul_sum, pderiv_mul, pderiv_radius_inl,
    pderiv_radius_inr, map_add, z, pderiv_X_self, one_mul]
  have h : ∀ i : Fin d, f + X (Sum.inl i) * pderiv (Sum.inl i) f +
        (w i * pderiv (Sum.inr i) f + radius d * pderiv (Sum.inl i) (pderiv (Sum.inr i) f)) =
        (radius d * pderiv (Sum.inl i) (pderiv (Sum.inr i) f) + f) +
          (X (Sum.inl i) * pderiv (Sum.inl i) f + w i * pderiv (Sum.inr i) f) := by
    intro i
    abel
  simp_rw [h]
  simp [Finset.sum_add_distrib]

/-- Multiplication by the radial square and contraction have scalar commutator on
each bihomogeneous component. -/
theorem contract_radius_mul_of_bidegree {p q : ℕ} {f : Poly d}
    (hf : f ∈ Bidegree d p q) :
    contract d (radius d * f) = radius d * contract d f + (d + p + q) • f := by
  rw [contract_radius_mul, euler_bidegree hf]
  simp only [add_smul, add_assoc]


end ReflectionHarmonics
