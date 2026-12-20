import OccupationMultiplicity
import SphereFiltration

open Matrix
open scoped BigOperators

namespace ReflectionEntropy

noncomputable def wordPower {d : ℕ} (n : ℕ) (v : Fin d → ℂ) : Word d n → ℂ :=
  fun u => ∏ i, v (u i)

noncomputable def occupationPower {d : ℕ} (n : ℕ) (v : Fin d → ℂ) : Sym (Fin d) n → ℂ :=
  fun s => ReflectionHarmonics.occupationFactor s *
    ∏ i : Fin d, v i ^ (s : Multiset (Fin d)).count i

theorem occupationEmbedding_apply_power {d n : ℕ} (v : Fin d → ℂ) :
    occupationEmbedding d n *ᵥ occupationPower n v = wordPower n v := by
  classical
  funext u
  rw [Matrix.mulVec, dotProduct, wordPower, word_product_eq_occupation]
  have hterm (s : Sym (Fin d) n) :
      occupationEmbedding d n u s * occupationPower n v s =
        if s = wordOccupation u then
          (∏ i : Fin d, v i ^ (wordOccupation u : Multiset (Fin d)).count i) else 0 := by
    by_cases h : s = wordOccupation u
    · subst s
      rw [ite_eq_left rfl]
      simp only [occupationEmbedding, ite_true, occupationPower, ReflectionHarmonics.occupationFactor]
      rw [← occupationMultiplicity_factorial]
      have hs : Real.sqrt (occupationMultiplicity (wordOccupation u) : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (by exact_mod_cast occupationMultiplicity_pos (wordOccupation u))).ne'
      change ((Real.sqrt (occupationMultiplicity (wordOccupation u) : ℝ))⁻¹ : ℝ) *
        ((Real.sqrt (occupationMultiplicity (wordOccupation u) : ℝ) : ℂ) * _) = _
      rw [Complex.ofReal_inv, ← mul_assoc,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs), one_mul]
    · simp [occupationEmbedding, Ne.symm h, h]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem tensorWords_wordPower {d n : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (v : Fin d → ℂ) :
    tensorWords n U *ᵥ wordPower n v = wordPower n (U *ᵥ v) := by
  funext u
  change (∑ w : Word d n, (∏ i, U (u i) (w i)) * (∏ i, v (w i))) =
    ∏ i : Fin n, ∑ j : Fin d, U (u i) j * v j
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.prod_mul_distrib]

theorem compressedTensor_occupationPower {d n : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (v : Fin d → ℂ) :
    ((occupationEmbedding d n)ᴴ * tensorWords n U * occupationEmbedding d n) *ᵥ
      occupationPower n v = occupationPower n (U *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, occupationEmbedding_apply_power,
    tensorWords_wordPower, ← occupationEmbedding_apply_power, Matrix.mulVec_mulVec,
    occupationEmbedding_isometry, Matrix.one_mulVec]


end ReflectionEntropy
