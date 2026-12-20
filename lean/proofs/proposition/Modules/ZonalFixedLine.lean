import ZonalLift

open scoped BigOperators InnerProductSpace

namespace ReflectionHarmonics

variable {d : ℕ}

/-- A coordinate stabilizer on the sphere in the `UnitSphere` representation. -/
def SphereRayInvariant (i : Fin d) (F : UnitSphere d → ℂ) : Prop :=
  ∀ (U : ComplexWords d ≃ₗᵢ[ℂ] ComplexWords d), U (euclideanCoordinate i) = euclideanCoordinate i →
    ∀ v : UnitSphere d,
      F ⟨(U (WithLp.toLp 2 v.val)).ofLp,
        (norm_one_iff_unitSphere _).1 ((U.norm_map _).trans ((norm_one_iff_unitSphere
          (WithLp.toLp 2 v.val)).2 v.property))⟩ = F v

/-- The fixed functions of the sphere filtration are exactly coordinate polynomials. -/
theorem sphereRayInvariant_exists_polynomial {i j : Fin d} (hij : i ≠ j) (k : ℕ)
    {F : UnitSphere d → ℂ} (hF : F ∈ spherePolynomials d k) (hInv : SphereRayInvariant i F) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ k ∧ ∀ v, F v = P.eval (Complex.normSq (v.val i) : ℂ) := by
  obtain ⟨f,rfl⟩ := hF
  have hInv' : RayInvariant i (fun v => evaluateAt (fun l => v l) f) := by
    intro U hU v hv
    exact hInv U hU ⟨v.ofLp,(norm_one_iff_unitSphere v).1 hv⟩
  obtain ⟨P,hP,hEq⟩ := rayInvariant_exists_polynomial hij k f hInv'
  refine ⟨P,hP,fun v => ?_⟩
  exact hEq (WithLp.toLp 2 v.val) ((norm_one_iff_unitSphere (WithLp.toLp 2 v.val)).2 v.property)

theorem sphereRayInvariant_of_polynomial {i : Fin d} {P : Polynomial ℂ} {F : UnitSphere d → ℂ}
    (hF : ∀ v, F v = P.eval (Complex.normSq (v.val i) : ℂ)) : SphereRayInvariant i F := by
  intro U hU v
  rw [hF,hF]
  have h : (U (WithLp.toLp 2 v.val)) i = v.val i := by
    rw [← euclideanCoordinate_inner, ← hU, U.inner_map_map, euclideanCoordinate_inner]
  change P.eval (Complex.normSq ((U (WithLp.toLp 2 v.val)) i) : ℂ) =
    P.eval (Complex.normSq (v.val i) : ℂ)
  rw [h]

theorem sphereRayInvariant_iff_polynomial {i j : Fin d} (hij : i ≠ j) (k : ℕ)
    {F : UnitSphere d → ℂ} (hF : F ∈ spherePolynomials d k) :
    SphereRayInvariant i F ↔
      ∃ P : Polynomial ℂ, P.natDegree ≤ k ∧ ∀ v, F v = P.eval (Complex.normSq (v.val i) : ℂ) :=
  ⟨sphereRayInvariant_exists_polynomial hij k hF,
    fun ⟨_, _, h⟩ => sphereRayInvariant_of_polynomial h⟩

theorem sphereRayInvariant_zero_mem_span {i j : Fin d} (hij : i ≠ j)
    {F G : UnitSphere d → ℂ} (hF : F ∈ spherePolynomials d 0)
    (hG : G ∈ spherePolynomials d 0) (hInvF : SphereRayInvariant i F)
    (hInvG : SphereRayInvariant i G) (hFnz : F ≠ 0) : G ∈ ℂ ∙ F := by
  obtain ⟨P,hP,hPF⟩ := sphereRayInvariant_exists_polynomial hij 0 hF hInvF
  obtain ⟨Q,hQ,hQG⟩ := sphereRayInvariant_exists_polynomial hij 0 hG hInvG
  have hPc : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hP
  have hQc : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hQ
  have hPnz : P.coeff 0 ≠ 0 := by
    intro hz
    apply hFnz
    funext v
    rw [hPF v,hPc,Polynomial.eval_C,hz]
    rfl
  refine Submodule.mem_span_singleton.2 ⟨Q.coeff 0 / P.coeff 0, ?_⟩
  funext v
  simp only [Pi.smul_apply, smul_eq_mul, hPF v, hQG v]
  conv_lhs => rw [hPc,Polynomial.eval_C]
  conv_rhs => rw [hQc,Polynomial.eval_C]
  simpa only [Polynomial.coeff_C_zero] using div_mul_cancel₀ (Q.coeff 0) hPnz

private theorem exists_residual_polynomial {i j : Fin d} (hij : i ≠ j) (k : ℕ)
    {W : Submodule ℂ (UnitSphere d → ℂ)} (hW : W ≤ spherePolynomials d (k+1))
    (hDisj : Disjoint W (spherePolynomials d k)) {F G : UnitSphere d → ℂ}
    (hF : F ∈ W) (hG : G ∈ W) (hInvF : SphereRayInvariant i F) (hInvG : SphereRayInvariant i G)
    (hFnz : F ≠ 0) : ∃ c : ℂ, G = c • F := by
  obtain ⟨P,hP,hPF⟩ := sphereRayInvariant_exists_polynomial hij (k+1) (hW hF) hInvF
  obtain ⟨Q,hQ,hQG⟩ := sphereRayInvariant_exists_polynomial hij (k+1) (hW hG) hInvG
  have hPnz : P.coeff (k+1) ≠ 0 := by
    intro h0
    have hPk : P.natDegree ≤ k := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.2
      intro n hn
      rcases eq_or_lt_of_le (show k+1 ≤ n by omega) with he|he
      · rw [← he,h0]
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hP.trans_lt he)
    have hF' : F ∈ spherePolynomials d k := by
      have hh := coordinatePolynomial_mem i k P hPk
      rwa [show (fun v : UnitSphere d => P.eval (Complex.normSq (v.val i) : ℂ)) = F from funext fun v => (hPF v).symm] at hh
    exact hFnz (Submodule.disjoint_def.1 hDisj F hF hF')
  let c := Q.coeff (k+1) / P.coeff (k+1)
  let R := Q - Polynomial.C c * P
  have hR : R.natDegree ≤ k := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.2
    intro n hn
    simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rcases eq_or_lt_of_le (show k+1 ≤ n by omega) with he|he
    · rw [← he]
      unfold c
      rw [div_mul_cancel₀ _ hPnz,sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hQ.trans_lt he),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hP.trans_lt he),mul_zero,sub_self]
  have hGR : G - c • F ∈ spherePolynomials d k := by
    have hh := coordinatePolynomial_mem i k R hR
    have he : (fun v : UnitSphere d => R.eval (Complex.normSq (v.val i) : ℂ)) = G - c • F := by
      funext v
      simp [R, hPF v, hQG v, Pi.smul_apply, smul_eq_mul]
    rwa [he] at hh
  refine ⟨c, sub_eq_zero.1 ?_⟩
  exact Submodule.disjoint_def.1 hDisj _ (W.sub_mem hG (W.smul_mem _ hF)) hGR

/-- A linear complement to the preceding sphere filtration has at most one fixed direction.
This applies directly to the orthogonal layer in any transported Hilbert norm. -/
theorem sphereRayInvariant_layer_mem_span {i j : Fin d} (hij : i ≠ j) (k : ℕ)
    {W : Submodule ℂ (UnitSphere d → ℂ)} (hW : W ≤ spherePolynomials d (k+1))
    (hDisj : Disjoint W (spherePolynomials d k)) {F G : UnitSphere d → ℂ}
    (hF : F ∈ W) (hG : G ∈ W) (hInvF : SphereRayInvariant i F) (hInvG : SphereRayInvariant i G)
    (hFnz : F ≠ 0) : G ∈ ℂ ∙ F := by
  obtain ⟨c,hc⟩ := exists_residual_polynomial hij k hW hDisj hF hG hInvF hInvG hFnz
  exact Submodule.mem_span_singleton.2 ⟨c,hc.symm⟩

end ReflectionHarmonics
