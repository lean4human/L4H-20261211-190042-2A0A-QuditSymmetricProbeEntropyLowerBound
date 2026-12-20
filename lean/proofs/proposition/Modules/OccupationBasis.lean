import OccupationProjection

open Matrix
open scoped BigOperators

namespace ReflectionEntropy

private noncomputable def occupationScale {d n : ℕ} (s : Sym (Fin d) n) : ℝ :=
  (Real.sqrt (occupationMultiplicity s))⁻¹

private theorem occupationScale_sq {d n : ℕ} (s : Sym (Fin d) n) :
    (occupationScale s)^2 = (occupationMultiplicity s : ℝ)⁻¹ := by
  rw [occupationScale, inv_pow, Real.sq_sqrt (by positivity)]

noncomputable def occupationEmbedding (d n : ℕ) :
    Matrix (Word d n) (Sym (Fin d) n) ℂ :=
  fun u s => if wordOccupation u=s then (occupationScale s : ℂ) else 0

theorem occupationEmbedding_isometry (d n : ℕ) :
    (occupationEmbedding d n)ᴴ * occupationEmbedding d n = 1 := by
  classical
  ext s t
  rw [Matrix.mul_apply]
  by_cases h : s=t
  · subst t
    rw [Matrix.one_apply_eq]
    have hterms : ∀ u : Word d n,
        (occupationEmbedding d n)ᴴ s u * occupationEmbedding d n u s =
          if wordOccupation u = s then ((occupationScale s : ℂ)^2) else 0 := by
      intro u
      by_cases hu : wordOccupation u=s
      · simp [Matrix.conjTranspose_apply, occupationEmbedding, hu, pow_two]
      · simp [Matrix.conjTranspose_apply, occupationEmbedding, hu]
    simp only [hterms, ← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul]
    change (occupationMultiplicity s : ℂ) * (occupationScale s : ℂ)^2 = 1
    have hh : (occupationScale s : ℂ)^2 = (occupationMultiplicity s : ℂ)⁻¹ := by
      simpa only [Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast] using congrArg Complex.ofReal (occupationScale_sq s)
    rw [hh, mul_inv_cancel₀ (by exact_mod_cast (occupationMultiplicity_pos s).ne')]
  · rw [Matrix.one_apply_ne h]
    apply Finset.sum_eq_zero
    intro u _
    by_cases hu : wordOccupation u=s
    · have ht : wordOccupation u ≠ t := hu.trans_ne h
      simp [Matrix.conjTranspose_apply, occupationEmbedding, ht]
    · simp [Matrix.conjTranspose_apply, occupationEmbedding, hu]

theorem occupationEmbedding_projection (d n : ℕ) :
    occupationEmbedding d n * (occupationEmbedding d n)ᴴ = symmetrizer d n := by
  classical
  ext u v
  rw [Matrix.mul_apply, symmetrizer_apply_occupation]
  by_cases h : wordOccupation u = wordOccupation v
  · rw [ite_eq_left h]
    have hterms : ∀ s : Sym (Fin d) n,
        occupationEmbedding d n u s * (occupationEmbedding d n)ᴴ s v =
          if s = wordOccupation u then ((occupationScale (wordOccupation u) : ℂ)^2) else 0 := by
      intro s
      by_cases hs : s=wordOccupation u
      · subst s
        simp [Matrix.conjTranspose_apply, occupationEmbedding, h, pow_two]
      · simp [Matrix.conjTranspose_apply, occupationEmbedding, hs, Ne.symm hs]
    simp only [hterms, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simpa only [Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast] using congrArg Complex.ofReal (occupationScale_sq (wordOccupation u))
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro s _
    by_cases hu : wordOccupation u=s
    · have hv : wordOccupation v ≠ s := fun hv => h (hu.trans hv.symm)
      simp [Matrix.conjTranspose_apply, occupationEmbedding, hv]
    · simp [Matrix.conjTranspose_apply, occupationEmbedding, hu]


end ReflectionEntropy
