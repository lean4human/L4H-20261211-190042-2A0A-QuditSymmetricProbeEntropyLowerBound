import OccupationAdjoint

open scoped InnerProductSpace

namespace ReflectionHarmonics

variable {d n : ℕ}

/-- The kernel of contraction in balanced bidegree. -/
noncomputable def harmonicSpace (d : ℕ) : (k : ℕ) → Submodule ℂ (Bidegree d k k)
  | 0 => ⊤
  | k + 1 => LinearMap.ker (balancedContract d k)

theorem mem_harmonicSpace {k : ℕ} (f : Bidegree d k k) :
    f ∈ harmonicSpace d k ↔ contract d (f : Poly d) = 0 := by
  cases k with
  | zero => simp [harmonicSpace, contract_eq_zero_of_bidegree_zero f.property]
  | succ k =>
    rw [harmonicSpace, LinearMap.mem_ker]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- Number of vectors in a basis of the harmonic component at degree `k`. -/
def harmonicMultiplicity (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (Nat.choose (k + 1 + d - 1) (k + 1)) ^ 2 - (Nat.choose (k + d - 1) k) ^ 2

theorem finrank_harmonicSpace (hd : 0 < d) (k : ℕ) :
    Module.finrank ℂ (harmonicSpace d k) = harmonicMultiplicity d k := by
  cases k with
  | zero =>
    rw [harmonicSpace, finrank_top, finrank_bidegree_zero, harmonicMultiplicity]
  | succ k => exact finrank_harmonic_succ hd k

theorem radius_ne_zero (hd : 0 < d) : radius d ≠ 0 := by
  let i : Fin d := ⟨0, hd⟩
  let v : Fin d → ℂ := Pi.single i 1
  have he : (∑ j, Complex.normSq (v j)) = 1 := by simp [v, Pi.single_apply]
  intro h
  have hh := evaluateAt_radius v
  rw [h, map_zero, he, Complex.ofReal_one] at hh
  exact zero_ne_one hh

/-- Multiplication by `R^(n-k)` from the harmonic component into the physical Hilbert space. -/
noncomputable def physicalHarmonicLift (d n : ℕ) (k : Fin (n + 1)) :
    harmonicSpace d k.val →ₗ[ℂ] PhysicalSpace d n :=
  (physicalPolynomial d n).symm.toLinearMap.comp <|
    ((Algebra.lmul ℂ (Poly d) (radius d ^ (n - k.val))).comp
      ((Bidegree d k.val k.val).subtype.comp (harmonicSpace d k.val).subtype)).codRestrict _ (fun f => by
      change radius d ^ (n - k.val) * (f.val : Poly d) ∈ Bidegree d n n
      have h := radius_pow_mul_mem_bidegree f.val.property (n - k.val)
      simpa only [Nat.sub_add_cancel (Nat.le_of_lt_succ k.isLt)] using h)

theorem physicalHarmonicLift_symbol (k : Fin (n + 1)) (h : harmonicSpace d k.val) :
    (physicalPolynomial d n (physicalHarmonicLift d n k h) : Poly d) =
      radius d ^ (n - k.val) * (h.val : Poly d) := by
  change ((physicalPolynomial d n) ((physicalPolynomial d n).symm _) : Poly d) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem physicalHarmonicLift_injective (hd : 0 < d) (k : Fin (n + 1)) :
    Function.Injective (physicalHarmonicLift d n k) := by
  intro f g h
  have he := congrArg (fun x => (physicalPolynomial d n x : Poly d)) h
  rw [physicalHarmonicLift_symbol, physicalHarmonicLift_symbol] at he
  exact Subtype.ext (Subtype.ext (mul_left_cancel₀ (pow_ne_zero _ (radius_ne_zero hd)) he))

noncomputable def physicalHarmonicSector (d n : ℕ) (k : Fin (n + 1)) :
    Submodule ℂ (PhysicalSpace d n) :=
  LinearMap.range (physicalHarmonicLift d n k)

theorem finrank_physicalHarmonicSector (hd : 0 < d) (k : Fin (n + 1)) :
    Module.finrank ℂ (physicalHarmonicSector d n k) = harmonicMultiplicity d k.val := by
  unfold physicalHarmonicSector
  rw [LinearMap.finrank_range_of_inj (physicalHarmonicLift_injective hd k), finrank_harmonicSpace hd]

def radialEigenvalue (d n : ℕ) (k : Fin (n + 1)) : ℕ :=
  n * (n + (d - 1)) - k.val * (k.val + (d - 1))

theorem radialEigenvalue_injective (d n : ℕ) : Function.Injective (radialEigenvalue d n) := by
  intro i j h
  have hm := (harmonicParameter_strictMono d).monotone
  have hi := hm (Nat.le_of_lt_succ i.isLt)
  have hj := hm (Nat.le_of_lt_succ j.isLt)
  apply Fin.ext
  apply (harmonicParameter_strictMono d).injective
  dsimp [radialEigenvalue] at h
  change i.val * (i.val + (d - 1)) ≤ n * (n + (d - 1)) at hi
  change j.val * (j.val + (d - 1)) ≤ n * (n + (d - 1)) at hj
  change i.val * (i.val + (d - 1)) = j.val * (j.val + (d - 1))
  omega

theorem physicalRadial_apply_of_mem_sector (hd : 0 < d) (k : Fin (n + 1))
    {x : PhysicalSpace d n} (hx : x ∈ physicalHarmonicSector d n k) :
    physicalRadial d n x = (radialEigenvalue d n k : ℂ) • x := by
  obtain ⟨h, rfl⟩ := hx
  apply (physicalPolynomial d n).injective
  apply Subtype.ext
  rw [physicalRadial_symbol, map_smul]
  change radialContract d (physicalPolynomial d n (physicalHarmonicLift d n k h) : Poly d) =
    (radialEigenvalue d n k : ℂ) • (physicalPolynomial d n (physicalHarmonicLift d n k h) : Poly d)
  rw [physicalHarmonicLift_symbol, Nat.cast_smul_eq_nsmul]
  exact radialContract_of_balanced_harmonic hd (Nat.le_of_lt_succ k.isLt) h.val.property
    ((mem_harmonicSpace h.val).mp h.property)

theorem physicalHarmonicSector_orthogonalFamily (hd : 0 < d) (n : ℕ) :
    OrthogonalFamily ℂ (fun k => physicalHarmonicSector d n k)
      (fun k => (physicalHarmonicSector d n k).subtypeₗᵢ) := by
  intro i j hij x y
  have hi : (x : PhysicalSpace d n) ∈ Module.End.eigenspace (physicalRadial d n)
      (radialEigenvalue d n i : ℂ) :=
    Module.End.mem_eigenspace_iff.mpr (physicalRadial_apply_of_mem_sector hd i x.property)
  have hj : (y : PhysicalSpace d n) ∈ Module.End.eigenspace (physicalRadial d n)
      (radialEigenvalue d n j : ℂ) :=
    Module.End.mem_eigenspace_iff.mpr (physicalRadial_apply_of_mem_sector hd j y.property)
  have hne : (radialEigenvalue d n i : ℂ) ≠ (radialEigenvalue d n j : ℂ) :=
    fun h => hij (radialEigenvalue_injective d n (Nat.cast_injective h))
  exact (physicalRadial_isSymmetric d n).orthogonalFamily_eigenspaces hne
    ⟨x.val, hi⟩ ⟨y.val, hj⟩

theorem physicalHarmonicSector_iSup (hd : 0 < d) (n : ℕ) :
    (⨆ k, physicalHarmonicSector d n k) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨h, ⟨hh, hsum⟩, _⟩ := fischer_decomposition hd (physicalPolynomial d n x).property
  let k (i : Fin (n + 1)) : Fin (n + 1) := ⟨n - i.val, by omega⟩
  let h' (i : Fin (n + 1)) : harmonicSpace d (k i).val :=
    ⟨⟨h i, (hh i).1⟩, (mem_harmonicSpace _).mpr (hh i).2⟩
  let y (i : Fin (n + 1)) := physicalHarmonicLift d n (k i) (h' i)
  have he : x = ∑ i, y i := by
    apply (physicalPolynomial d n).injective
    apply Subtype.ext
    rw [map_sum, Submodule.coe_sum, hsum]
    apply Finset.sum_congr rfl
    intro i _
    change _ = (physicalPolynomial d n (physicalHarmonicLift d n (k i) (h' i)) : Poly d)
    rw [physicalHarmonicLift_symbol]
    have hi : n - (k i).val = i.val := by dsimp [k]; have := i.isLt; omega
    rw [hi]
  rw [he]
  apply Submodule.sum_mem
  intro i _
  exact (le_iSup (physicalHarmonicSector d n) (k i)) ⟨h' i, rfl⟩

theorem physicalHarmonicSector_isInternal (hd : 0 < d) (n : ℕ) :
    DirectSum.IsInternal (physicalHarmonicSector d n) :=
  (physicalHarmonicSector_orthogonalFamily hd n).isInternal_iff.mpr
    (by rw [physicalHarmonicSector_iSup hd n, Submodule.top_orthogonal_eq_bot])

/-- An orthonormal basis with each sector indexed by its exact multiplicity. -/
noncomputable def physicalHarmonicBasis (hd : 0 < d) (n : ℕ) :
    OrthonormalBasis (Σ k : Fin (n + 1), Fin (harmonicMultiplicity d k.val)) ℂ (PhysicalSpace d n) :=
  (physicalHarmonicSector_isInternal hd n).collectedOrthonormalBasis
    (physicalHarmonicSector_orthogonalFamily hd n) (fun k =>
      (stdOrthonormalBasis ℂ (physicalHarmonicSector d n k)).reindex
        (finCongr (finrank_physicalHarmonicSector hd k)))

theorem physicalHarmonicBasis_mem (hd : 0 < d) (n : ℕ)
    (a : Σ k : Fin (n + 1), Fin (harmonicMultiplicity d k.val)) :
    physicalHarmonicBasis hd n a ∈ physicalHarmonicSector d n a.1 :=
  (physicalHarmonicSector_isInternal hd n).collectedOrthonormalBasis_mem _ _ a

theorem physicalRadial_apply_basis (hd : 0 < d) (n : ℕ)
    (a : Σ k : Fin (n + 1), Fin (harmonicMultiplicity d k.val)) :
    physicalRadial d n (physicalHarmonicBasis hd n a) =
      (radialEigenvalue d n a.1 : ℂ) • physicalHarmonicBasis hd n a :=
  physicalRadial_apply_of_mem_sector hd a.1 (physicalHarmonicBasis_mem hd n a)

/-- The radially lifted harmonics exhaust the eigenspace at their scalar. -/
theorem physicalHarmonicSector_eq_eigenspace (hd : 0 < d) (k : Fin (n + 1)) :
    physicalHarmonicSector d n k =
      Module.End.eigenspace (physicalRadial d n) (radialEigenvalue d n k : ℂ) := by
  apply le_antisymm
  · intro x hx
    exact Module.End.mem_eigenspace_iff.mpr (physicalRadial_apply_of_mem_sector hd k hx)
  · intro x hx
    let b := physicalHarmonicBasis hd n
    have hTx := Module.End.mem_eigenspace_iff.mp hx
    rw [← b.sum_repr x]
    apply Submodule.sum_mem
    intro a _
    by_cases ha : a.1 = k
    · apply Submodule.smul_mem
      rw [← ha]
      exact physicalHarmonicBasis_mem hd n a
    · have hTa : physicalRadial d n (b a) = (radialEigenvalue d n a.1 : ℂ) • b a :=
        physicalRadial_apply_basis hd n a
      have h := physicalRadial_isSymmetric d n (b a) x
      rw [hTa, hTx, inner_smul_left, inner_smul_right, starRingEnd_apply, star_natCast] at h
      have hn : (radialEigenvalue d n a.1 : ℂ) ≠ (radialEigenvalue d n k : ℂ) :=
        fun he => ha (radialEigenvalue_injective d n (Nat.cast_injective he))
      have hz : ⟪b a, x⟫_ℂ = 0 := by
        apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hn)
        rw [sub_mul, h, sub_self]
      rw [b.repr_apply_apply, hz, zero_smul]
      exact Submodule.zero_mem _


end ReflectionHarmonics
