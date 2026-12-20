import CyclicSphereKernel

open scoped InnerProductSpace

namespace ReflectionEntropy

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- A cyclic vector with a one-dimensional stabilizer-fixed space rules out proper
invariant subspaces in a finite-dimensional unitary action. -/
theorem eq_bot_or_eq_top_of_cyclic_fixed_line [FiniteDimensional ℂ E] {G : Type*}
    (U : G → E ≃ₗᵢ[ℂ] E) (v : E) (S : Set G)
    (hSpan : Submodule.span ℂ (Set.range (fun g => U g v)) = ⊤)
    (hv : ∀ g ∈ S, U g v = v)
    (hFix : ∀ x, (∀ g ∈ S, U g x = x) → x ∈ ℂ ∙ v)
    (W : Submodule ℂ E) (hW : ∀ g, W.map (U g).toLinearEquiv.toLinearMap = W) :
    W = ⊥ ∨ W = ⊤ := by
  have hComm (g : G) (x : E) : W.starProjection (U g x) = U g (W.starProjection x) := by
    have h := (U g).toLinearIsometry.map_starProjection W x
    change U g (W.starProjection x) = (W.map (U g).toLinearEquiv.toLinearMap).starProjection (U g x) at h
    simpa only [hW g] using h.symm
  obtain ⟨c, hc⟩ := linearMap_eq_smul_of_cyclic_fixed_line U W.starProjection.toLinearMap
    v S hSpan hComm hv hFix
  have hProj (x : E) : W.starProjection x = c • x := by
    exact LinearMap.congr_fun hc x
  by_cases hz : c = 0
  · left
    apply (Submodule.eq_bot_iff _).2
    intro x hx
    calc
      _ = W.starProjection x := (W.starProjection_eq_self_iff.2 hx).symm
      _ = _ := by rw [hProj, hz, zero_smul]
  · right
    apply Submodule.eq_top_iff'.2
    intro x
    have hx := W.starProjection_apply_mem (c⁻¹ • x)
    rwa [hProj, smul_smul, mul_inv_cancel₀ hz, one_smul] at hx

private theorem intertwiner_ker_map {G : Type*} {U : G → E ≃ₗᵢ[ℂ] E}
    {V : G → F ≃ₗᵢ[ℂ] F} {T : E →ₗ[ℂ] F}
    (hT : ∀ g x, T (U g x) = V g (T x)) (g : G) :
    (LinearMap.ker T).map (U g).toLinearEquiv.toLinearMap = LinearMap.ker T := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change T (U g y) = 0
    rw [hT, LinearMap.mem_ker.1 hy, map_zero]
  · intro hx
    refine ⟨(U g).symm x, LinearMap.mem_ker.2 ?_, (U g).apply_symm_apply x⟩
    apply (V g).injective
    rw [← hT, (U g).apply_symm_apply, LinearMap.mem_ker.1 hx, map_zero]

private theorem intertwiner_range_map {G : Type*} {U : G → E ≃ₗᵢ[ℂ] E}
    {V : G → F ≃ₗᵢ[ℂ] F} {T : E →ₗ[ℂ] F}
    (hT : ∀ g x, T (U g x) = V g (T x)) (g : G) :
    (LinearMap.range T).map (V g).toLinearEquiv.toLinearMap = LinearMap.range T := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨U g x, hT g x⟩
  · rintro ⟨x, rfl⟩
    exact ⟨T ((U g).symm x), ⟨_, rfl⟩,
      (hT g ((U g).symm x)).symm.trans (congrArg T ((U g).apply_symm_apply x))⟩

/-- A linear map between irreducible unitary actions of unequal dimensions that commutes
with the actions vanishes. -/
theorem intertwiner_eq_zero_of_finrank_ne {G : Type*} (U : G → E ≃ₗᵢ[ℂ] E)
    (V : G → F ≃ₗᵢ[ℂ] F) (T : E →ₗ[ℂ] F)
    (hU : ∀ W : Submodule ℂ E, (∀ g, W.map (U g).toLinearEquiv.toLinearMap = W) → W = ⊥ ∨ W = ⊤)
    (hV : ∀ W : Submodule ℂ F, (∀ g, W.map (V g).toLinearEquiv.toLinearMap = W) → W = ⊥ ∨ W = ⊤)
    (hDim : Module.finrank ℂ E ≠ Module.finrank ℂ F)
    (hT : ∀ g x, T (U g x) = V g (T x)) : T = 0 := by
  rcases hU _ (intertwiner_ker_map hT) with hKer | hKer
  · rcases hV _ (intertwiner_range_map hT) with hRange | hRange
    · exact LinearMap.range_eq_bot.1 hRange
    · let equiv := LinearEquiv.ofBijective T ⟨LinearMap.ker_eq_bot.1 hKer, LinearMap.range_eq_top.1 hRange⟩
      exact False.elim (hDim equiv.finrank_eq)
  · exact LinearMap.ker_eq_top.1 hKer

end ReflectionEntropy
