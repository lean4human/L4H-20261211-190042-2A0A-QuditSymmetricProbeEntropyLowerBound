import ProjectiveOverlap

open scoped InnerProductSpace

namespace ReflectionEntropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Pairing against a spanning family detects equality in a finite complex inner product space. -/
theorem span_range_eq_top_of_inner_separates [FiniteDimensional ℂ E] {α : Type*}
    (v : α → E) (h : ∀ x : E, (∀ a, ⟪v a, x⟫_ℂ = 0) → x = 0) :
    Submodule.span ℂ (Set.range v) = ⊤ := by
  let W := Submodule.span ℂ (Set.range v)
  apply (Submodule.orthogonal_eq_bot_iff (K := W)).1
  apply (Submodule.eq_bot_iff _).2
  intro x hx
  apply h x
  intro a
  apply W.inner_right_of_mem_orthogonal _ hx
  exact Submodule.subset_span (Set.mem_range_self a)

/-- The orbit of a projection of a cyclic vector spans the invariant subspace. -/
theorem span_projected_orbit_eq_top [FiniteDimensional ℂ E] {G : Type*}
    (U : G → E ≃ₗᵢ[ℂ] E) (W : Submodule ℂ E) (v : E)
    (hSpan : Submodule.span ℂ (Set.range (fun g => U g v)) = ⊤) :
    Submodule.span ℂ (Set.range (fun g => W.orthogonalProjectionOnto (U g v))) = ⊤ := by
  apply span_range_eq_top_of_inner_separates
  intro x hx
  have hO : (x : E) ∈ (Submodule.span ℂ (Set.range (fun g => U g v)))ᗮ := by
    rw [Submodule.mem_orthogonal']
    have hK : Submodule.span ℂ (Set.range (fun g => U g v)) ≤ LinearMap.ker (innerₛₗ ℂ (x : E)) := by
      apply Submodule.span_le.2
      rintro _ ⟨g,rfl⟩
      apply LinearMap.mem_ker.2
      rw [innerₛₗ_apply_apply, ← W.inner_orthogonalProjectionOnto_eq_of_mem_left x]
      exact inner_eq_zero_symm.1 (hx g)
    intro y hy
    exact LinearMap.mem_ker.1 (hK hy)
  rw [hSpan, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hO
  exact Subtype.ext hO

/-- A commuting endomorphism that has a cyclic vector as an eigenvector is scalar. -/
theorem linearMap_eq_smul_of_cyclic_eigenvector {G : Type*}
    (U : G → E ≃ₗᵢ[ℂ] E) (T : E →ₗ[ℂ] E) (v : E) (c : ℂ)
    (hSpan : Submodule.span ℂ (Set.range (fun g => U g v)) = ⊤)
    (hT : ∀ g x, T (U g x) = U g (T x)) (hv : T v = c • v) :
    T = c • LinearMap.id := by
  have hKer : Submodule.span ℂ (Set.range (fun g => U g v)) ≤
      LinearMap.ker (T - c • LinearMap.id) := by
    apply Submodule.span_le.2
    rintro _ ⟨g,rfl⟩
    simp [LinearMap.mem_ker, hT, hv]
  rw [hSpan, top_le_iff, LinearMap.ker_eq_top, sub_eq_zero] at hKer
  exact hKer

/-- A commuting endomorphism is scalar if any vector fixed by the given stabilizer belongs to
one cyclic line. -/
theorem linearMap_eq_smul_of_cyclic_fixed_line {G : Type*}
    (U : G → E ≃ₗᵢ[ℂ] E) (T : E →ₗ[ℂ] E) (v : E) (S : Set G)
    (hSpan : Submodule.span ℂ (Set.range (fun g => U g v)) = ⊤)
    (hT : ∀ g x, T (U g x) = U g (T x)) (hv : ∀ g ∈ S, U g v = v)
    (hFix : ∀ x, (∀ g ∈ S, U g x = x) → x ∈ ℂ ∙ v) :
    ∃ c : ℂ, T = c • LinearMap.id := by
  have hTv : T v ∈ ℂ ∙ v := by
    apply hFix
    intro g hg
    rw [← hT g v, hv g hg]
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.1 hTv
  exact ⟨c, linearMap_eq_smul_of_cyclic_eigenvector U T v c hSpan hT hc.symm⟩

end ReflectionEntropy
