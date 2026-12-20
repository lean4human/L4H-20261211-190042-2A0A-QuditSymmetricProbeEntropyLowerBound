import PhysicalFiltrationSector

open Matrix Polynomial ReflectionHarmonics
open scoped BigOperators InnerProductSpace

namespace ReflectionEntropy

theorem zonal_basis_sphere {d n : ℕ} (i : Fin d) (j : ℕ) (hj : j ≤ n)
    (v : UnitSphere d) :
    physicalSphereMap d n (WithLp.toLp 2 (zonalVector (n:=n) i (fun r => (r.choose j : ℂ)))) v =
      (n.choose j : ℂ) * (Complex.normSq (v.val i) : ℂ)^j := by
  rw [physicalSphereMap_eval, physicalSymbol_zonal_bernstein]
  have h := congrArg Complex.ofReal (bernstein_choose n j hj (Complex.normSq (v.val i)))
  unfold bernsteinTransform at h
  push_cast at h
  exact h

theorem physicalZonal_fixed {d n : ℕ} (i : Fin d) (f : ℕ → ℂ)
    (U : unitary (ReflectionMeasure.SmallMat d)) (hU : U ∈ coordinateStabilizer i) :
    compressedIsometry d n U (WithLp.toLp 2 (zonalVector i f)) =
      WithLp.toLp 2 (zonalVector i f) := by
  have hd : 0 < d := by have := i.isLt; omega
  apply physicalSphereMap_injective d n hd
  funext v
  have he : (↑U⁻¹ : ReflectionMeasure.SmallMat d) *ᵥ (euclideanCoordinate i).ofLp =
      (euclideanCoordinate i).ofLp := by
    have h : (U : ReflectionMeasure.SmallMat d) *ᵥ (euclideanCoordinate i).ofLp =
      (euclideanCoordinate i).ofLp := hU
    conv_lhs => rw [← h, mulVec_mulVec]
    have hh : (↑U⁻¹ : ReflectionMeasure.SmallMat d) * (↑U : ReflectionMeasure.SmallMat d) = 1 :=
      congrArg Subtype.val (inv_mul_cancel U)
    rw [hh, one_mulVec]
  have hcoord : ((↑U⁻¹ : ReflectionMeasure.SmallMat d) *ᵥ v.val) i = v.val i := by
    have hcol : (U : ReflectionMeasure.SmallMat d) *ᵥ Pi.single i 1 = Pi.single i 1 := by
      change (U : ReflectionMeasure.SmallMat d) *ᵥ (euclideanCoordinate i).ofLp = (euclideanCoordinate i).ofLp at hU
      simpa [euclideanCoordinate, EuclideanSpace.single] using hU
    have hg : ∀ j, (U : ReflectionMeasure.SmallMat d) j i = (Pi.single i (1:ℂ) : Fin d → ℂ) j := by
      intro j
      simpa [mulVec_single_one] using congrFun hcol j
    rw [show (↑U⁻¹ : ReflectionMeasure.SmallMat d) = (↑U : ReflectionMeasure.SmallMat d)ᴴ from rfl,
      Matrix.mulVec, dotProduct]
    simp_rw [Matrix.conjTranspose_apply, hg]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  have hw : ∑ j, Complex.normSq (((↑U⁻¹ : ReflectionMeasure.SmallMat d) *ᵥ v.val) j)=1 := by
    rw [normSq_mulVec_eq _ (Unitary.star_mul_self_of_mem (U⁻¹).property)]
    exact v.property
  rw [physicalSphereMap_eval, physicalSphereMap_eval, compressedIsometry_apply,
    WithLp.ofLp_toLp, physicalSymbol_eval_covariance]
  rw [physicalSymbol_zonal_bernstein i f ⟨_, hw⟩, physicalSymbol_zonal_bernstein]
  simp only [hcoord]

theorem fixed_vector_orthogonal_to_zonalPolynomial {d n : ℕ} (hd : 3 ≤ d)
    (i j : Fin d) (hij : i ≠ j) (k : Fin (n+1)) (Q : ℝ[X])
    (hOrth : ∀ p : ℝ[X], p.natDegree < k.val →
      (∑ r ∈ Finset.range (n+1), occupationWeight (d-2) n r * Q.eval (r:ℝ) * p.eval (r:ℝ)) = 0)
    (l : Fin (n+1)) (hl : l.val < k.val)
    (x : CompressedSpace d n)
    (hx : physicalSphereMap d n x ∈ spherePolynomials d l.val)
    (hFix : ∀ U ∈ coordinateStabilizer i, compressedIsometry d n U x = x) :
    ⟪WithLp.toLp 2 (zonalVector (n:=n) i (fun r => ((Q.eval (r:ℝ):ℝ):ℂ))), x⟫_ℂ = 0 := by
  obtain ⟨P,hP,hPeval⟩ := sphereRayInvariant_exists_polynomial hij l.val hx
    (physicalSphereMap_fixed i x hFix)
  let B (j : ℕ) : CompressedSpace d n :=
    WithLp.toLp 2 (zonalVector (n:=n) i (fun r => (r.choose j : ℂ)))
  let c (j : ℕ) : ℂ := P.coeff j / (n.choose j : ℂ)
  have hxB : x = ∑ j ∈ Finset.range (l.val+1), c j • B j := by
    apply physicalSphereMap_injective d n (by omega)
    rw [map_sum]
    funext v
    rw [hPeval, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hP), Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [eval_mul, eval_C, eval_pow, eval_X, show B j = WithLp.toLp 2 (zonalVector (n:=n) i (fun r => (r.choose j : ℂ))) from rfl, zonal_basis_sphere i j (by omega)]
    have hn : (n.choose j : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : j≤n)).ne'
    unfold c
    field_simp
  rw [hxB, inner_sum]
  apply Finset.sum_eq_zero
  intro m hm
  rw [inner_smul_right, show B m = WithLp.toLp 2 (zonalVector (n:=n) i (fun r => (r.choose m : ℂ))) from rfl, zonalVector_inner (by omega) i]
  have hm' := Finset.mem_range.mp hm
  let R : ℝ[X] := descPochhammer ℝ m
  have hR : R.natDegree < k.val := by rw [show R = descPochhammer ℝ m from rfl, descPochhammer_natDegree]; omega
  have hh := hOrth R hR
  have he (r : ℕ) : R.eval (r:ℝ) = (m.factorial:ℝ) * (r.choose m:ℝ) := by
    rw [show R=descPochhammer ℝ m from rfl, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  simp_rw [he] at hh
  unfold occupationWeight at hh
  have hh' : (∑ r ∈ Finset.range (n+1), (((n-r+(d-2)).choose (d-2)):ℝ) *
      Q.eval (r:ℝ) * (r.choose m:ℝ)) = 0 := by
    have hp : (m.factorial : ℝ) ≠ 0 := by positivity
    apply (mul_eq_zero.mp ?_).resolve_left hp
    rw [Finset.mul_sum, ← hh]
    apply Finset.sum_congr rfl
    intro r _
    ring
  have h := congrArg Complex.ofReal hh'
  push_cast at h
  simp only [Complex.star_def, Complex.conj_ofReal]
  rw [h, mul_zero]


end ReflectionEntropy
