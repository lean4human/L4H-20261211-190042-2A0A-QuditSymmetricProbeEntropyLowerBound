import PhysicalLayer
import PhysicalHarmonicSectors
import SpectralMultiplicity

open Matrix ReflectionHarmonics
open scoped InnerProductSpace

namespace ReflectionEntropy

variable {d n : ℕ}

theorem physicalPolynomial_covariance' (U : unitary (ReflectionMeasure.SmallMat d))
    (x : CompressedSpace d n) :
    physicalPolynomial d n (compressedIsometry d n U x) =
      bidegreeRepresentation d n n U (physicalPolynomial d n x) := by
  have h := compressedIsometry_apply (n := n) U x.ofLp
  rw [WithLp.toLp_ofLp] at h
  rw [h, physicalPolynomial_apply, physicalPolynomial_apply]
  exact physicalSymbol_covariance U x.ofLp

theorem physicalRadial_commute_action (U : unitary (ReflectionMeasure.SmallMat d))
    (x : CompressedSpace d n) :
    physicalRadial d n (compressedIsometry d n U x) =
      compressedIsometry d n U (physicalRadial d n x) := by
  apply (physicalPolynomial d n).injective
  have hR (y : CompressedSpace d n) : physicalPolynomial d n (physicalRadial d n y) =
      balancedRadialContract d n (physicalPolynomial d n y) := by
    unfold physicalRadial
    rw [LinearEquiv.conj_apply]
    change (physicalPolynomial d n) ((physicalPolynomial d n).symm
      (balancedRadialContract d n ((physicalPolynomial d n) y))) = _
    rw [LinearEquiv.apply_symm_apply]
  rw [hR, physicalPolynomial_covariance', physicalPolynomial_covariance', hR]
  exact LinearMap.congr_fun (balancedRadialContract_commute_representation n U).eq _

theorem physicalHarmonicSector_map_eq (hd : 0 < d) (k : Fin (n+1))
    (U : unitary (ReflectionMeasure.SmallMat d)) :
    (physicalHarmonicSector d n k).map (compressedIsometry d n U).toLinearEquiv.toLinearMap =
      physicalHarmonicSector d n k := by
  let W := physicalHarmonicSector d n k
  have hmem (V : unitary (ReflectionMeasure.SmallMat d)) (x : CompressedSpace d n)
      (hx : x ∈ W) : compressedIsometry d n V x ∈ W := by
    rw [show W = Module.End.eigenspace (physicalRadial d n) (radialEigenvalue d n k : ℂ) from
      physicalHarmonicSector_eq_eigenspace hd k, Module.End.mem_eigenspace_iff]
    rw [physicalRadial_commute_action, physicalRadial_apply_of_mem_sector hd k hx, map_smul]
  have hInv (x : CompressedSpace d n) :
      compressedIsometry d n U (compressedIsometry d n U⁻¹ x) = x := by
    have h1 := compressedIsometry_apply (n := n) U⁻¹ x.ofLp
    rw [WithLp.toLp_ofLp] at h1
    rw [h1, compressedIsometry_apply, Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one,
      Matrix.one_mulVec, WithLp.toLp_ofLp]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hmem U y hy
  · intro hx
    exact ⟨compressedIsometry d n U⁻¹ x,hmem U⁻¹ x hx,hInv x⟩

theorem physicalHarmonicSector_degree (k : Fin (n+1)) :
    (physicalHarmonicSector d n k).map (physicalSphereMap d n) ≤ spherePolynomials d k.val := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨h,rfl⟩ := hx
  refine ⟨h.val, ?_⟩
  funext v
  change evaluateAt v.val (h.val : Poly d) = evaluateAt v.val
    (physicalPolynomial d n (physicalHarmonicLift d n k h) : Poly d)
  rw [physicalHarmonicLift_symbol, evaluateAt_radius_pow_mul v.val v.property]

theorem physicalHarmonicSector_disjoint_predecessor (hd : 0 < d) (k : Fin (n+1))
    (l : ℕ) (hl : k.val = l+1) :
    Disjoint ((physicalHarmonicSector d n k).map (physicalSphereMap d n)) (spherePolynomials d l) := by
  apply Submodule.disjoint_def.2
  rintro F ⟨x,hx,rfl⟩ ⟨g,hg⟩
  obtain ⟨h,rfl⟩ := hx
  have he (v : UnitSphere d) : evaluateAt v.val (g : Poly d) = evaluateAt v.val (h.val : Poly d) := by
    have hh := congrFun hg v
    change evaluateAt v.val (g : Poly d) =
      evaluateAt v.val (physicalPolynomial d n (physicalHarmonicLift d n k h) : Poly d) at hh
    rw [physicalHarmonicLift_symbol, evaluateAt_radius_pow_mul v.val v.property] at hh
    exact hh
  have hr : radius d * (g : Poly d) ∈ Bidegree d k.val k.val := by
    rw [hl]
    simpa [add_comm] using radius_pow_mul_mem_bidegree g.property 1
  have hEq : (h.val : Poly d) = radius d * (g : Poly d) := by
    have hEq' : h.val = ⟨radius d * (g : Poly d), hr⟩ := by
      apply (evaluateAt_sphere_injective hd)
      funext v
      change evaluateAt v.val (h.val : Poly d) = evaluateAt v.val (radius d * (g : Poly d))
      rw [map_mul, evaluateAt_radius, v.property, Complex.ofReal_one, one_mul]
      exact (he v).symm
    exact congrArg Subtype.val hEq'
  have hΔ := (mem_harmonicSpace h.val).1 h.property
  rw [hEq] at hΔ
  have hz : (g : Poly d) = 0 := harmonic_radial_eq_zero hd g.property hΔ
  have hh : h = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    simp only [hEq, hz, mul_zero, Submodule.coe_zero]
  rw [hh, map_zero, map_zero]

theorem harmonicMultiplicity_eq_spectral (hd : 3 ≤ d) (k : ℕ) :
    harmonicMultiplicity d k = spectralMultiplicity (d-2) k := by
  cases k with
  | zero => rfl
  | succ k =>
    change (k+1+d-1).choose (k+1)^2 - (k+d-1).choose k^2 =
      (k+1+(d-2)+1).choose (d-2+1)^2 - (k+(d-2)+1).choose (d-2+1)^2
    have h₁ : (k+1+d-1).choose (k+1) = (k+1+(d-2)+1).choose (d-2+1) := by
      rw [← Nat.choose_symm (by omega : k+1 ≤ k+1+d-1)]
      congr 1 <;> omega
    have h₂ : (k+d-1).choose k = (k+(d-2)+1).choose (d-2+1) := by
      rw [← Nat.choose_symm (by omega : k ≤ k+d-1)]
      congr 1 <;> omega
    rw [h₁,h₂]

theorem physicalHarmonicSector_nonzero (hd : 3 ≤ d) (k : Fin (n+1)) :
    physicalHarmonicSector d n k ≠ ⊥ := by
  intro h
  have he := finrank_physicalHarmonicSector (n := n) (by omega : 0 < d) k
  rw [h, finrank_bot, harmonicMultiplicity_eq_spectral hd] at he
  exact (spectralMultiplicity_pos (d-2) k.val).ne' he.symm

theorem physicalHarmonicSector_irreducible (hd : 3 ≤ d) (k : Fin (n+1))
    (V : Submodule ℂ (physicalHarmonicSector d n k))
    (hV : ∀ U, V.map (layerIsometry (physicalHarmonicSector d n k)
      (physicalHarmonicSector_map_eq (by omega : 0 < d) k) U).toLinearEquiv.toLinearMap = V) :
    V = ⊥ ∨ V = ⊤ := by
  have hd' : 0 < d := by omega
  let i : Fin d := ⟨0,hd'⟩
  let j : Fin d := ⟨1,by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; contradiction
  exact layer_irreducible _ (physicalHarmonicSector_map_eq hd' k)
    (physicalHarmonicSector_nonzero hd k) hij k.val (physicalHarmonicSector_degree k)
    (physicalHarmonicSector_disjoint_predecessor hd' k) V hV

end ReflectionEntropy
