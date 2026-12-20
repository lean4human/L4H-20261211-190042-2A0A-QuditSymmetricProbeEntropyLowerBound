import PolynomialPullback
import RadialSpectrum

open Matrix MvPolynomial

namespace ReflectionHarmonics

variable {d : ℕ}

/-- The formal chain rule for a substitution with fixed coordinate derivatives. -/
theorem pderiv_substitution {σ τ : Type*} {ι : Type*} [Fintype ι]
    (F : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ) (j : τ) (s : ι → σ) (a : ι → ℂ)
    (hX : ∀ k, pderiv j (F (X k)) = ∑ i, C (a i) * F (pderiv (s i) (X k)))
    (f : MvPolynomial σ ℂ) :
    pderiv j (F f) = ∑ i, C (a i) * F (pderiv (s i) f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp [show F (C c) = C c from F.commutes c]
  | add f g hf hg =>
    simp [hf, hg, mul_add, Finset.sum_add_distrib]
  | mul_X f k hf =>
    rw [map_mul, pderiv_mul, hf, hX]
    simp only [pderiv_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

private theorem pderiv_pullbackVariable_inl (A : CoordMatrix d) (i : Fin d) (k : Variables d) :
    pderiv (Sum.inl i) (pullbackVariable A k) =
      ∑ j : Fin d, C (A j i) * polyPullback A (pderiv (Sum.inl j) (X k)) := by
  classical
  cases k with
  | inl k =>
    simp [pullbackVariable, z, pderiv_X, Pi.single_apply, eq_comm]
  | inr k =>
    simp [pullbackVariable, w, pderiv_X]

private theorem pderiv_pullbackVariable_inr (A : CoordMatrix d) (i : Fin d) (k : Variables d) :
    pderiv (Sum.inr i) (pullbackVariable A k) =
      ∑ j : Fin d, C (star (A j i)) * polyPullback A (pderiv (Sum.inr j) (X k)) := by
  classical
  cases k with
  | inl k =>
    simp [pullbackVariable, z, pderiv_X]
  | inr k =>
    simp [pullbackVariable, w, pderiv_X, Pi.single_apply, eq_comm]

theorem pderiv_polyPullback_inl (A : CoordMatrix d) (i : Fin d) (f : Poly d) :
    pderiv (Sum.inl i) (polyPullback A f) =
      ∑ j : Fin d, C (A j i) * polyPullback A (pderiv (Sum.inl j) f) :=
  pderiv_substitution (polyPullback A) (Sum.inl i) Sum.inl (fun j => A j i)
    (fun k => (congrArg (pderiv (Sum.inl i)) (polyPullback_X A k)).trans
      (pderiv_pullbackVariable_inl A i k)) f

theorem pderiv_polyPullback_inr (A : CoordMatrix d) (i : Fin d) (f : Poly d) :
    pderiv (Sum.inr i) (polyPullback A f) =
      ∑ j : Fin d, C (star (A j i)) * polyPullback A (pderiv (Sum.inr j) f) :=
  pderiv_substitution (polyPullback A) (Sum.inr i) Sum.inr (fun j => star (A j i))
    (fun k => (congrArg (pderiv (Sum.inr i)) (polyPullback_X A k)).trans
      (pderiv_pullbackVariable_inr A i k)) f

/-- Contraction commutes with pullback under the row orthogonality identity. -/
theorem contract_polyPullback (A : CoordMatrix d) (hA : A * Aᴴ = 1) (f : Poly d) :
    contract d (polyPullback A f) = polyPullback A (contract d f) := by
  classical
  let P (j k : Fin d) := polyPullback A (pderiv (Sum.inl j) (pderiv (Sum.inr k) f))
  simp only [contract_apply, pderiv_polyPullback_inr, map_sum, pderiv_C_mul,
    pderiv_polyPullback_inl, Finset.mul_sum]
  change (∑ i : Fin d, ∑ k : Fin d, ∑ j : Fin d, C (star (A k i)) * (C (A j i) * P j k)) =
    ∑ j : Fin d, P j j
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  have hentry (j : Fin d) : (∑ i : Fin d, A j i * star (A k i)) = (1 : CoordMatrix d) j k := by
    exact congrArg (fun M : CoordMatrix d => M j k) hA
  have hrearrange (j i : Fin d) :
      C (star (A k i)) * (C (A j i) * P j k) = C (A j i * star (A k i)) * P j k := by
    rw [map_mul]
    ring
  simp_rw [hrearrange, ← Finset.sum_mul, ← map_sum, hentry, Matrix.one_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem radialContract_polyPullback (A : CoordMatrix d)
    (hA : Aᴴ * A = 1) (hA' : A * Aᴴ = 1) (f : Poly d) :
    radialContract d (polyPullback A f) = polyPullback A (radialContract d f) := by
  rw [radialContract_apply, radialContract_apply, map_mul,
    polyPullback_radius A hA, contract_polyPullback A hA']

theorem polyPullback_mem_harmonic (A : CoordMatrix d) (hA : A * Aᴴ = 1)
    {p q : ℕ} {f : Poly d} (hf : f ∈ Bidegree d p q) (hΔ : contract d f = 0) :
    polyPullback A f ∈ Bidegree d p q ∧ contract d (polyPullback A f) = 0 := by
  exact ⟨polyPullback_mem_bidegree A hf, by rw [contract_polyPullback A hA, hΔ, map_zero]⟩

theorem radialContract_mem_balanced {n : ℕ} {f : Poly d} (hf : f ∈ Bidegree d n n) :
    radialContract d f ∈ Bidegree d n n := by
  cases n with
  | zero =>
    rw [radialContract_apply, contract_eq_zero_of_bidegree_zero hf, mul_zero]
    exact Submodule.zero_mem _
  | succ n =>
    have h := radius_pow_mul_mem_bidegree (contract_mem_bidegree hf) 1
    simpa only [pow_one, add_comm, radialContract_apply] using h

noncomputable def balancedRadialContract (d n : ℕ) : Module.End ℂ (Bidegree d n n) :=
  (radialContract d).restrict (fun _ hf => radialContract_mem_balanced hf)

theorem balancedRadialContract_commute_representation (n : ℕ) (U : unitary (CoordMatrix d)) :
    Commute (balancedRadialContract d n) (bidegreeRepresentation d n n U) := by
  show balancedRadialContract d n * bidegreeRepresentation d n n U =
    bidegreeRepresentation d n n U * balancedRadialContract d n
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  change radialContract d (polyPullback (U : CoordMatrix d)ᴴ f.val) =
    polyPullback (U : CoordMatrix d)ᴴ (radialContract d f.val)
  apply radialContract_polyPullback
  · rw [conjTranspose_conjTranspose]
    exact Unitary.mul_star_self_of_mem U.property
  · rw [conjTranspose_conjTranspose]
    exact Unitary.star_mul_self_of_mem U.property


end ReflectionHarmonics
