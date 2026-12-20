import ProjectiveOverlap
import SphereFiltration

open scoped InnerProductSpace BigOperators
open MvPolynomial ReflectionEntropy

namespace ReflectionHarmonics

abbrev ComplexWords (d : ℕ) := EuclideanSpace ℂ (Fin d)

noncomputable def euclideanCoordinate (i : Fin d) : ComplexWords d := EuclideanSpace.single i 1

@[simp] theorem euclideanCoordinate_norm (i : Fin d) : ‖euclideanCoordinate i‖ = 1 := by
  simp [euclideanCoordinate, PiLp.norm_single]

theorem euclideanCoordinate_orthogonal {i j : Fin d} (h : i ≠ j) :
    ⟪euclideanCoordinate i, euclideanCoordinate j⟫_ℂ = 0 := by
  simp [euclideanCoordinate, EuclideanSpace.inner_single_left, h]

theorem euclideanCoordinate_inner (i : Fin d) (v : ComplexWords d) :
    ⟪euclideanCoordinate i,v⟫_ℂ = v i := by
  simp [euclideanCoordinate, EuclideanSpace.inner_single_left]

theorem norm_one_iff_unitSphere (v : ComplexWords d) : ‖v‖ = 1 ↔ ∑ i, Complex.normSq (v i) = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg v) zero_le_one, EuclideanSpace.norm_sq_eq, one_pow]
  simp only [Complex.normSq_eq_norm_sq]

noncomputable def raySlice (i j : Fin d) (s t : ℂ) : ComplexWords d :=
  s • euclideanCoordinate i + t • euclideanCoordinate j

theorem raySlice_apply (i j : Fin d) (s t : ℂ) (l : Fin d) :
    raySlice i j s t l = (if l=i then s else 0) + (if l=j then t else 0) := by
  simp only [raySlice, PiLp.add_apply, PiLp.smul_apply, euclideanCoordinate, PiLp.single_apply,
    smul_eq_mul]
  split_ifs <;> simp

theorem raySlice_unit {i j : Fin d} (hij : i ≠ j) (s t : ℂ)
    (h : ‖s‖^2+‖t‖^2=1) : ‖raySlice i j s t‖=1 := by
  have ho : ⟪s • euclideanCoordinate i,t • euclideanCoordinate j⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, euclideanCoordinate_orthogonal hij, mul_zero, mul_zero]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
  unfold raySlice
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho, ← sq, ← sq,
    norm_smul, norm_smul, euclideanCoordinate_norm, euclideanCoordinate_norm, mul_one, mul_one, one_pow]
  exact h

def RayInvariant {d : ℕ} (i : Fin d) (F : ComplexWords d → ℂ) : Prop :=
  ∀ (U : ComplexWords d ≃ₗᵢ[ℂ] ComplexWords d), U (euclideanCoordinate i) = euclideanCoordinate i →
    ∀ v, ‖v‖=1 → F (U v)=F v

theorem evaluateAt_euclidean_phase (k : ℕ) (f : Bidegree d k k) {c : ℂ} (hc : ‖c‖=1)
    (v : ComplexWords d) : evaluateAt (fun l => (c • v) l) f = evaluateAt (fun l => v l) f := by
  change evaluateAt (fun l => c * v l) f = evaluateAt (fun l => v l) f
  exact evaluateAt_unit_phase _ (by rw [Complex.normSq_eq_norm_sq, hc, one_pow]) f

theorem rayInvariant_eq_of_overlap {i : Fin d} {F : ComplexWords d → ℂ}
    (hF : RayInvariant i F) (hPhase : ∀ c : ℂ, ‖c‖ = 1 → ∀ v, F (c • v) = F v)
    {v w : ComplexWords d} (hv : ‖v‖=1) (hw : ‖w‖=1)
    (h : Complex.normSq (v i) = Complex.normSq (w i)) : F v=F w := by
  obtain ⟨U,c,hc,hU,hV⟩ := exists_isometry_of_projective_overlap_eq
    (euclideanCoordinate_norm i) hv (euclideanCoordinate_norm i) hw (by
      simpa only [euclideanCoordinate_inner, Complex.normSq_eq_norm_sq] using h)
  rw [← hF U hU v hv, hV, hPhase c hc]

end ReflectionHarmonics
