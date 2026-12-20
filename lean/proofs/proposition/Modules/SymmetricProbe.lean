import ProjectiveCovariance

open MeasureTheory Matrix
open scoped BigOperators ComplexOrder

namespace ReflectionMeasure

/-- The overlap of two literal probes is the normalized symmetric-power trace. -/
theorem amplitude_overlap {d n : ℕ} (x y : Coordinates d) :
    let R : Matrix (Fin d) (Fin d) ℂ := reflection x
    let S : Matrix (Fin d) (Fin d) ℂ := reflection y
    (∑ u : ProbeIndex d n, star (amplitude x u) * amplitude y u) =
      (ReflectionEntropy.tensorWords n
        (Rᴴ * S) *
        ReflectionEntropy.symmetrizer d n).trace / (dimension d n : ℂ) := by
  classical
  let R : Matrix (Fin d) (Fin d) ℂ := reflection x
  let S : Matrix (Fin d) (Fin d) ℂ := reflection y
  let P := ReflectionEntropy.symmetrizer d n
  let X : Matrix (Word d n) (Word d n) ℂ := ReflectionEntropy.tensorWords n R * P
  let Y : Matrix (Word d n) (Word d n) ℂ := ReflectionEntropy.tensorWords n S * P
  let s : ℂ := (Real.sqrt (dimension d n : ℝ) : ℂ)
  have hs : star s = s := by simp [s]
  have hsq : s*s=(dimension d n : ℂ) := by
    dsimp only [s]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
  have he (u : ProbeIndex d n) :
      star (amplitude x u) * amplitude y u =
        (star (X u.1 u.2) * Y u.1 u.2) / (dimension d n : ℂ) := by
    rw [ReflectionEntropy.frozen_amplitude_eq, ReflectionEntropy.frozen_amplitude_eq]
    change star (X u.1 u.2 / s) * (Y u.1 u.2 / s) = _
    change (starRingEnd ℂ) (X u.1 u.2 / s) * (Y u.1 u.2 / s) = _
    rw [map_div₀, starRingEnd_apply, starRingEnd_apply, hs, div_mul_div_comm, hsq]
  simp_rw [he]
  rw [← Finset.sum_div]
  have htrace : (∑ u : ProbeIndex d n, star (X u.1 u.2) * Y u.1 u.2) =
      Matrix.trace (Xᴴ*Y) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  rw [htrace]
  have hX : Xᴴ * Y = ReflectionEntropy.tensorWords n (Rᴴ*S) * P := by
    have hAdj : Xᴴ = P * ReflectionEntropy.tensorWords n Rᴴ := by
      unfold X
      rw [Matrix.conjTranspose_mul, ReflectionEntropy.tensorWords_map_adjoint]
      congr 1
      exact ReflectionEntropy.symmetrizer_adjoint d n
    rw [hAdj]
    calc
      _ = (P * (ReflectionEntropy.tensorWords n Rᴴ *
          ReflectionEntropy.tensorWords n S)) * P := by
        simp only [Y, Matrix.mul_assoc]
      _ = _ := by
        let T : Matrix (Word d n) (Word d n) ℂ := ReflectionEntropy.tensorWords n (Rᴴ * S)
        have hm := ReflectionEntropy.tensorWords_map_mul (n := n) Rᴴ S
        change (P * (ReflectionEntropy.tensorWords n Rᴴ * ReflectionEntropy.tensorWords n S)) * P = T * P
        rw [hm]
        change (P*T)*P = T*P
        have hc : P*T = T*P := ReflectionEntropy.symmetrizer_commutes_tensor _
        rw [hc, Matrix.mul_assoc, ReflectionEntropy.symmetrizer_idempotent]
  rw [hX]


end ReflectionMeasure
