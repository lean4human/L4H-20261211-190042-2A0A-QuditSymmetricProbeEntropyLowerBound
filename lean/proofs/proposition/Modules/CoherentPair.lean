import OccupationPower
import CompressedAction

open Matrix
open scoped BigOperators Kronecker

namespace ReflectionEntropy

noncomputable def coherentPair {d : ℕ} (n : ℕ) (v : Fin d → ℂ) : OccupationPair d n → ℂ :=
  fun s => occupationPower n v s.2 * star (occupationPower n v s.1)

theorem coherentPair_conjugate {d n : ℕ} (v : Fin d → ℂ) (s : OccupationPair d n) :
    star (coherentPair n v s) = ReflectionHarmonics.symbolWeight s *
      (∏ i : Fin d, v i ^ (s.1 : Multiset (Fin d)).count i) *
      (∏ i : Fin d, (star (v i)) ^ (s.2 : Multiset (Fin d)).count i) := by
  simp only [coherentPair, occupationPower, star_mul, map_prod, map_pow,
    ReflectionHarmonics.symbolWeight, ReflectionHarmonics.occupationFactor,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  ring

theorem symbol_eq_coherent_pair {d n : ℕ} (x : OccupationPair d n → ℂ) (v : Fin d → ℂ) :
    ReflectionHarmonics.evaluateAt v (ReflectionHarmonics.symbol x : ReflectionHarmonics.Poly d) =
      (star (coherentPair n v)) ⬝ᵥ x := by
  rw [ReflectionHarmonics.evaluateAt_symbol, dotProduct]
  apply Finset.sum_congr rfl
  intro s _
  change _ = star (coherentPair n v s) * _
  rw [coherentPair_conjugate]
  ring

noncomputable def coherentPairStandard {d : ℕ} (n : ℕ) (v : Fin d → ℂ) : OccupationPair d n → ℂ :=
  fun s => occupationPower n v s.1 * star (occupationPower n v s.2)

theorem coherentPairStandard_conjugate {d n : ℕ} (v : Fin d → ℂ) :
    star (coherentPairStandard n v) = coherentPair n v := by
  funext s
  simp [coherentPairStandard, coherentPair, star_mul]

theorem coherentPairStandard_covariance {d n : ℕ}
    (U : unitary (ReflectionMeasure.SmallMat d)) (v : Fin d → ℂ) :
    compressedRepresentation d n U *ᵥ coherentPairStandard n v =
      coherentPairStandard n ((U : ReflectionMeasure.SmallMat d) *ᵥ v) := by
  let E := occupationEmbedding d n
  let R := (U : ReflectionMeasure.SmallMat d)
  let T := tensorWords n R
  let B := Eᴴ*T*E
  have hE : E.map (starRingEnd ℂ) = E := by
    ext i j
    by_cases h : wordOccupation i = j <;> simp [E, occupationEmbedding, h]
  have hE' : Eᴴ.map (starRingEnd ℂ) = Eᴴ := by
    ext i j
    have he := congrArg (fun M : Matrix (Word d n) (Sym (Fin d) n) ℂ => M j i) hE
    change star (E j i) = E j i at he
    simp [Matrix.conjTranspose_apply, starRingEnd_apply, he]
  have hB : compressedRepresentation d n U = B ⊗ₖ B.map (starRingEnd ℂ) := by
    change ((E ⊗ₖ E)ᴴ * (T ⊗ₖ T.map (starRingEnd ℂ)) * (E ⊗ₖ E)) = _
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]
    simp only [B, Matrix.map_mul, hE, hE']
  rw [hB]
  funext s
  have h1 := congrFun (compressedTensor_occupationPower R v) s.1
  have h2 := congrFun (compressedTensor_occupationPower R v) s.2
  change (B *ᵥ occupationPower n v) s.1 = occupationPower n (R *ᵥ v) s.1 at h1
  change (B *ᵥ occupationPower n v) s.2 = occupationPower n (R *ᵥ v) s.2 at h2
  change (∑ q : OccupationPair d n, (B s.1 q.1 * star (B s.2 q.2)) *
    (occupationPower n v q.1 * star (occupationPower n v q.2))) = _
  simp only [Fintype.sum_prod_type, show ∀ a b : Sym (Fin d) n,
    B s.1 a * star (B s.2 b) * (occupationPower n v a * star (occupationPower n v b)) =
      (B s.1 a * occupationPower n v a) * star (B s.2 b * occupationPower n v b) by
        intros; rw [star_mul]; ring, ← Finset.mul_sum,
    ← Finset.sum_mul, coherentPairStandard]
  rw [← star_sum]
  change (B *ᵥ occupationPower n v) s.1 * star ((B *ᵥ occupationPower n v) s.2) = _
  rw [h1,h2]


end ReflectionEntropy
