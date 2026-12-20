import ZonalSector

open ReflectionHarmonics Polynomial
open scoped BigOperators InnerProductSpace

namespace ReflectionEntropy

noncomputable def reflectionZonal {d : ℕ} (n : ℕ) (i : Fin d) : CompressedSpace d n :=
  WithLp.toLp 2 (zonalVector (n:=n) i (fun r => (-1:ℂ)^r))

theorem zonalPolynomial_norm_sq {d n : ℕ} (hd : 3 ≤ d) (i : Fin d) (Q : ℝ[X]) :
    ‖zonalPolynomial (n:=n) i Q‖^2 =
      ∑ r ∈ Finset.range (n+1), occupationWeight (d-2) n r * (Q.eval (r:ℝ))^2 := by
  have he := inner_self_eq_norm_sq (𝕜:=ℂ) (zonalPolynomial (n:=n) i Q)
  change (⟪zonalPolynomial (n:=n) i Q, zonalPolynomial (n:=n) i Q⟫_ℂ).re = _ at he
  rw [← he]
  change (⟪WithLp.toLp 2 (zonalVector (n:=n) i (fun r => ((Q.eval (r:ℝ):ℝ):ℂ))), WithLp.toLp 2 (zonalVector (n:=n) i (fun r => ((Q.eval (r:ℝ):ℝ):ℂ)))⟫_ℂ).re = _
  rw [zonalVector_inner (by omega) i]
  unfold occupationWeight
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp [pow_two, mul_assoc]

theorem zonalPolynomial_inner_reflection {d n : ℕ} (hd : 3 ≤ d) (i : Fin d) (Q : ℝ[X]) :
    ⟪zonalPolynomial (n:=n) i Q, reflectionZonal n i⟫_ℂ =
      ((∑ r ∈ Finset.range (n+1), occupationWeight (d-2) n r * Q.eval (r:ℝ) * (-1:ℝ)^r : ℝ):ℂ) := by
  unfold zonalPolynomial reflectionZonal
  rw [zonalVector_inner (by omega) i]
  unfold occupationWeight
  push_cast
  simp

theorem projection_reflection_eq_ratio {d n : ℕ} (hd : 3 ≤ d) (i j : Fin d) (hij : i ≠ j)
    (k : Fin (n+1)) (Q : ℝ[X]) (hdeg : Q.natDegree ≤ k.val)
    (hOrth : ∀ p : ℝ[X], p.natDegree < k.val →
      (∑ r ∈ Finset.range (n+1), occupationWeight (d-2) n r * Q.eval (r:ℝ) * p.eval (r:ℝ)) = 0)
    (hNorm : 0 < ∑ r ∈ Finset.range (n+1), occupationWeight (d-2) n r * (Q.eval (r:ℝ))^2) :
    ‖(physicalHarmonicSector d n k).starProjection (reflectionZonal n i)‖ ^ 2 =
      (∑ r ∈ Finset.range (n+1), occupationWeight (d-2) n r * Q.eval (r:ℝ) * (-1:ℝ)^r)^2 /
      (∑ r ∈ Finset.range (n+1), occupationWeight (d-2) n r * (Q.eval (r:ℝ))^2) := by
  let W := physicalHarmonicSector d n k
  let q := zonalPolynomial (n:=n) i Q
  let p := reflectionZonal (d:=d) n i
  have hd' : 0 < d := by omega
  have hq : q ∈ W := zonalPolynomial_mem_sector hd i j hij k Q hdeg hOrth
  have hnq : q ≠ 0 := by
    intro h
    have he := zonalPolynomial_norm_sq (n:=n) hd i Q
    change ‖q‖^2 = _ at he
    rw [h,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at he
    linarith
  let a : W := ⟨q,hq⟩
  let b : W := W.orthogonalProjectionOnto p
  have hfa : ∀ U ∈ coordinateStabilizer i,
      layerIsometry W (physicalHarmonicSector_map_eq hd' k) U a = a := by
    intro U hU
    apply Subtype.ext
    exact physicalZonal_fixed i _ U hU
  have hfb : ∀ U ∈ coordinateStabilizer i,
      layerIsometry W (physicalHarmonicSector_map_eq hd' k) U b = b := by
    intro U hU
    change layerIsometry W (physicalHarmonicSector_map_eq hd' k) U
      (W.orthogonalProjectionOnto p) = W.orthogonalProjectionOnto p
    rw [layerIsometry_projection, show compressedIsometry d n U p = p from physicalZonal_fixed i _ U hU]
  have hspan (v : W) (hv : ∀ U ∈ coordinateStabilizer i,
      layerIsometry W (physicalHarmonicSector_map_eq hd' k) U v = v) :
      v ∈ ℂ ∙ projectedCoherent W i :=
    layer_fixed_mem_span W (physicalHarmonicSector_map_eq hd' k)
      (physicalHarmonicSector_nonzero hd k) hij k.val (physicalHarmonicSector_degree k)
      (physicalHarmonicSector_disjoint_predecessor hd' k) v hv
  obtain ⟨α,ha⟩ := Submodule.mem_span_singleton.mp (hspan a hfa)
  obtain ⟨β,hb⟩ := Submodule.mem_span_singleton.mp (hspan b hfb)
  have hα : α ≠ 0 := by
    intro h
    rw [h,zero_smul] at ha
    exact hnq (congrArg Subtype.val ha.symm)
  have hb' : b = (β/α) • a := by rw [← ha,smul_smul,div_mul_cancel₀ _ hα,hb]
  let z := β/α
  have hm : W.starProjection p = z • q := congrArg Subtype.val hb'
  have hinner : ⟪q,p⟫_ℂ = z * ⟪q,q⟫_ℂ := by
    calc
      _ = ⟪W.starProjection q,p⟫_ℂ := by rw [Submodule.starProjection_eq_self_iff.mpr hq]
      _ = ⟪q,W.starProjection p⟫_ℂ := W.inner_starProjection_left_eq_right q p
      _ = _ := by rw [hm,inner_smul_right]
  have hsq : ‖q‖^2 = _ := zonalPolynomial_norm_sq hd i Q
  have hc : ⟪q,p⟫_ℂ = _ := zonalPolynomial_inner_reflection hd i Q
  have he : ⟪q,q⟫_ℂ = ((‖q‖^2:ℝ):ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re]
      exact (inner_self_eq_norm_sq (𝕜:=ℂ) q)
    · rw [Complex.ofReal_im]
      exact (inner_self_im (𝕜:=ℂ) q)
  rw [he, hc, hsq] at hinner
  have hz : z =
      (↑(∑ r ∈ Finset.range (n+1), occupationWeight (d-2) n r * Q.eval (r:ℝ) * (-1:ℝ)^r):ℂ) /
      (↑(∑ r ∈ Finset.range (n+1), occupationWeight (d-2) n r * (Q.eval (r:ℝ))^2):ℂ) := by
    apply (eq_div_iff (by exact_mod_cast hNorm.ne')).mpr
    exact hinner.symm
  change ‖W.starProjection p‖^2 = _
  rw [hm, norm_smul, mul_pow, hz, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, div_pow, sq_abs, sq_abs, hsq]
  field_simp


end ReflectionEntropy
