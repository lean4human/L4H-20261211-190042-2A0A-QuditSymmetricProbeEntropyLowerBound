import UnitaryTransport
import ProbeNormalization

open Matrix MeasureTheory
open scoped BigOperators ComplexOrder Kronecker

namespace ReflectionMeasure

theorem outer_mulVec {I : Type*} [Fintype I] (U : Matrix I I ℂ) (v : I → ℂ) :
    Matrix.vecMulVec (U *ᵥ v) (star (U *ᵥ v)) =
      U * Matrix.vecMulVec v (star v) * Uᴴ := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

theorem reflection_eq_outer {d : ℕ} (x : Coordinates d) :
    (reflection x : SmallMat d) =
      (1 : Matrix (Fin d) (Fin d) ℂ) - (2 / (radiusSquared x : ℂ)) • Matrix.vecMulVec (coordinate x) (star (coordinate x)) := by
  ext i j
  simp [reflection, Matrix.one_apply, Matrix.vecMulVec_apply, div_eq_mul_inv]
  ring

theorem reflection_transport {d : ℕ} (U : SmallMat d)
    (hU : Uᴴ * U=1) (hU' : U * Uᴴ=1) (x : Coordinates d) :
    let R : SmallMat d := reflection x
    let R' : SmallMat d := reflection (coordinateTransport U hU hU' x)
    R' = U * R * Uᴴ := by
  dsimp only
  rw [reflection_eq_outer, reflection_eq_outer, radius_transport, coordinate_transport, outer_mulVec]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU', Matrix.mul_smul, Matrix.smul_mul]

/-- Matrix of conjugation by the tensor power of U on vectorized operators. -/
def probeAction {d : ℕ} (n : ℕ) (U : SmallMat d) :
    Matrix (ProbeIndex d n) (ProbeIndex d n) ℂ :=
  Matrix.kronecker (ReflectionEntropy.tensorWords n U)
    ((ReflectionEntropy.tensorWords n U).map (starRingEnd ℂ))

private theorem vec_conjugation {W : Type*} [Fintype W] (T B : Matrix W W ℂ) (p : W × W) :
    ((Matrix.kronecker T (T.map (starRingEnd ℂ))) *ᵥ (fun q : W × W => B q.1 q.2)) p =
      (T * B * Tᴴ) p.1 p.2 := by
  have hex (a b : W) :
      T p.1 a * (starRingEnd ℂ) (T p.2 b) * B a b =
        T p.1 a * B a b * star (T p.2 b) := by
    rw [starRingEnd_apply]
    ring
  change (∑ q : W × W, (T p.1 q.1 * (starRingEnd ℂ) (T p.2 q.2)) * B q.1 q.2) =
    ∑ b, (∑ a, T p.1 a * B a b) * star (T p.2 b)
  simp only [Fintype.sum_prod_type, hex, Finset.sum_mul]
  exact Finset.sum_comm

theorem amplitude_transport {d n : ℕ} (U : SmallMat d)
    (hU : Uᴴ * U=1) (hU' : U * Uᴴ=1) (x : Coordinates d) :
    amplitude (coordinateTransport U hU hU' x) = probeAction n U *ᵥ amplitude x := by
  let T := ReflectionEntropy.tensorWords n U
  let R : SmallMat d := reflection x
  let S := ReflectionEntropy.symmetrizer d n
  let c : ℂ := (Real.sqrt (dimension d n : ℝ) : ℂ)
  have hb : ReflectionEntropy.tensorWords n
      (reflection (coordinateTransport U hU hU' x)) * S =
        T * (ReflectionEntropy.tensorWords n R * S) * Tᴴ := by
    rw [reflection_transport]
    change ReflectionEntropy.tensorWords n (U * R * Uᴴ) * S = _
    rw [← ReflectionEntropy.tensorWords_map_mul (U * R) Uᴴ,
      ← ReflectionEntropy.tensorWords_map_mul U R, ← ReflectionEntropy.tensorWords_map_adjoint]
    change T * ReflectionEntropy.tensorWords n R * Tᴴ * S = _
    have hc : Tᴴ * S = S * Tᴴ := by
      unfold T S
      rw [ReflectionEntropy.tensorWords_map_adjoint, ReflectionEntropy.symmetrizer_commutes_tensor]
    rw [Matrix.mul_assoc (T * ReflectionEntropy.tensorWords n R), hc]
    simp only [Matrix.mul_assoc]
  have hvec (y : Coordinates d) :
      amplitude (n := n) y = c⁻¹ • (fun p : ProbeIndex d n =>
        (ReflectionEntropy.tensorWords n (reflection y) * S) p.1 p.2) := by
    funext p
    rw [ReflectionEntropy.frozen_amplitude_eq]
    change _ = c⁻¹ * _
    rw [div_eq_mul_inv, mul_comm]
  rw [hvec, hvec, Matrix.mulVec_smul, hb]
  congr 1
  funext p
  exact (vec_conjugation T _ p).symm

theorem probeAction_adjoint_mul {d : ℕ} (n : ℕ) (U : SmallMat d)
    (hU : Uᴴ*U=1) : (probeAction n U)ᴴ * probeAction n U = 1 := by
  let T := ReflectionEntropy.tensorWords n U
  have hT : Tᴴ * T = 1 := by
    dsimp only [T]
    rw [ReflectionEntropy.tensorWords_map_adjoint, ReflectionEntropy.tensorWords_map_mul,
      hU, ReflectionEntropy.tensorWords_map_one]
  have hmap : (T.map (starRingEnd ℂ))ᴴ * T.map (starRingEnd ℂ) = 1 := by
    have he : (T.map (starRingEnd ℂ))ᴴ = Tᴴ.map (starRingEnd ℂ) := by
      ext i j
      simp
    rw [he, ← Matrix.map_mul, hT]
    exact Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _)
  change (Matrix.kronecker T (T.map (starRingEnd ℂ)))ᴴ *
    Matrix.kronecker T (T.map (starRingEnd ℂ)) = 1
  have he : (Matrix.kronecker T (T.map (starRingEnd ℂ)))ᴴ =
      Matrix.kronecker Tᴴ (T.map (starRingEnd ℂ))ᴴ := Matrix.conjTranspose_kronecker _ _
  rw [he]
  calc
    _ = Matrix.kronecker (Tᴴ*T) ((T.map (starRingEnd ℂ))ᴴ * T.map (starRingEnd ℂ)) :=
      (Matrix.mul_kronecker_mul Tᴴ T (T.map (starRingEnd ℂ))ᴴ (T.map (starRingEnd ℂ))).symm
    _ = 1 := by
      rw [hT, hmap]
      exact Matrix.one_kronecker_one

theorem probeAction_one (d n : ℕ) : probeAction n (1 : SmallMat d) = 1 := by
  unfold probeAction
  rw [ReflectionEntropy.tensorWords_map_one,
    Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _)]
  exact Matrix.one_kronecker_one

theorem probeAction_mul {d : ℕ} (n : ℕ) (U V : SmallMat d) :
    probeAction n (U * V) = probeAction n U * probeAction n V := by
  unfold probeAction
  rw [← ReflectionEntropy.tensorWords_map_mul U V, Matrix.map_mul]
  exact Matrix.mul_kronecker_mul _ _ _ _

/-- Tensor-power conjugation as a representation of the unitary group. -/
def probeRepresentation (d n : ℕ) :
    unitary (SmallMat d) →* Matrix (ProbeIndex d n) (ProbeIndex d n) ℂ :=
  let conjugation : SmallMat d →* Matrix (ProbeIndex d n) (ProbeIndex d n) ℂ :=
    { toFun := probeAction n
      map_one' := probeAction_one d n
      map_mul' := probeAction_mul n }
  conjugation.comp (unitary (SmallMat d)).subtype

theorem probeRepresentation_mem_unitary {d : ℕ} (n : ℕ) (U : unitary (SmallMat d)) :
    probeRepresentation d n U ∈ unitary (Matrix (ProbeIndex d n) (ProbeIndex d n) ℂ) := by
  let V : SmallMat d := U
  have hV : Vᴴ * V = 1 := Unitary.star_mul_self_of_mem U.property
  let W := probeAction n V
  change W ∈ unitary _
  have hW : Wᴴ * W = 1 := probeAction_adjoint_mul n V hV
  rw [Unitary.mem_iff]
  exact ⟨hW, mul_eq_one_comm.mp hW⟩


end ReflectionMeasure
