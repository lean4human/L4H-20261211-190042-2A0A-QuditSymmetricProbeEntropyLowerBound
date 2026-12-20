import ZonalPolynomial

open MvPolynomial
open scoped BigOperators InnerProductSpace

namespace ReflectionHarmonics

variable {d : ℕ}

noncomputable def radialLiftPolynomial (i : Fin d) (k : ℕ) (P : Polynomial ℂ) : Poly d :=
  ∑ j ∈ Finset.range (k+1), C (P.coeff j) * (z i * w i)^j * radius d^(k-j)

theorem radialLiftPolynomial_mem (i : Fin d) (k : ℕ) (P : Polynomial ℂ) :
    radialLiftPolynomial i k P ∈ Bidegree d k k := by
  have hz : (z i).IsWeightedHomogeneous (bidegreeWeight d) (1,0) :=
    isWeightedHomogeneous_X ℂ (bidegreeWeight d) (Sum.inl i)
  have hw : (w i).IsWeightedHomogeneous (bidegreeWeight d) (0,1) :=
    isWeightedHomogeneous_X ℂ (bidegreeWeight d) (Sum.inr i)
  have hzW : (z i * w i).IsWeightedHomogeneous (bidegreeWeight d) (1,1) := hz.mul hw
  apply Submodule.sum_mem
  intro j hj
  have hj' : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hh : C (P.coeff j) * (z i * w i)^j ∈ Bidegree d j j := by
    simpa using (hzW.pow j).C_mul (P.coeff j)
  have h := radius_pow_mul_mem_bidegree hh (k-j)
  rw [Nat.sub_add_cancel hj'] at h
  simpa only [mul_comm] using h

theorem evaluateAt_radialLiftPolynomial (i : Fin d) (k : ℕ) (P : Polynomial ℂ)
    (hP : P.natDegree ≤ k) (v : UnitSphere d) :
    evaluateAt v.val (radialLiftPolynomial i k P) = P.eval (Complex.normSq (v.val i) : ℂ) := by
  unfold radialLiftPolynomial
  rw [map_sum]
  conv_rhs => rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hP), Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  have hC (r : ℂ) : evaluateAt v.val (C r : Poly d) = r := by simp [evaluateAt]
  have hZ : evaluateAt v.val (z i * w i) = (Complex.normSq (v.val i) : ℂ) := by
    simp only [map_mul, z, w, evaluateAt, eval_X, Sum.elim_inl, Sum.elim_inr]
    exact Complex.mul_conj _
  simp only [map_mul, map_pow, hZ, evaluateAt_radius, v.property, Complex.ofReal_one,
    one_pow, mul_one, hC, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- Every scalar polynomial of degree at most k is realized on the unit sphere by a
balanced polynomial of bidegree (k,k). -/
theorem coordinatePolynomial_mem (i : Fin d) (k : ℕ) (P : Polynomial ℂ) (hP : P.natDegree ≤ k) :
    (fun v : UnitSphere d => P.eval (Complex.normSq (v.val i) : ℂ)) ∈ spherePolynomials d k := by
  refine ⟨⟨radialLiftPolynomial i k P, radialLiftPolynomial_mem i k P⟩, ?_⟩
  funext v
  exact evaluateAt_radialLiftPolynomial i k P hP v

private theorem rayInvariant_single_coordinate {i : Fin d} (U : ComplexWords d ≃ₗᵢ[ℂ] ComplexWords d)
    (hU : U (euclideanCoordinate i) = euclideanCoordinate i) (v : ComplexWords d) : (U v) i = v i := by
  rw [← euclideanCoordinate_inner, ← hU, U.inner_map_map, euclideanCoordinate_inner]

/-- The converse to `rayInvariant_exists_polynomial` on balanced sphere restrictions. -/
theorem rayInvariant_of_polynomial {i : Fin d} {k : ℕ} (f : Bidegree d k k) (P : Polynomial ℂ)
    (h : ∀ v : ComplexWords d, ‖v‖=1 → evaluateAt (fun l => v l) f = P.eval (Complex.normSq (v i) : ℂ)) :
    RayInvariant i (fun v => evaluateAt (fun l => v l) f) := by
  intro U hU v hv
  change evaluateAt (fun l => (U v) l) f = evaluateAt (fun l => v l) f
  rw [h _ (by simpa only [U.norm_map] using hv), h v hv, rayInvariant_single_coordinate U hU v]

theorem rayInvariant_iff_polynomial {i j : Fin d} (hij : i ≠ j) (k : ℕ) (f : Bidegree d k k) :
    RayInvariant i (fun v => evaluateAt (fun l => v l) f) ↔
      ∃ P : Polynomial ℂ, P.natDegree ≤ k ∧ ∀ v : ComplexWords d, ‖v‖=1 →
        evaluateAt (fun l => v l) f = P.eval (Complex.normSq (v i) : ℂ) :=
  ⟨rayInvariant_exists_polynomial hij k f, fun ⟨P,_,h⟩ => rayInvariant_of_polynomial f P h⟩

end ReflectionHarmonics
