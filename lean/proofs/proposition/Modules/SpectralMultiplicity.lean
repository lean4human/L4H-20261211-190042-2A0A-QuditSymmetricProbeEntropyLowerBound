import CandidateSpectrumApprox
import Mathlib.Data.Nat.Choose.Bounds

open Finset Set
open scoped BigOperators

namespace ReflectionEntropy

def dimensionNat (a k : ℕ) : ℕ := (k+a+1).choose (a+1)

def spectralMultiplicity (a k : ℕ) : ℕ :=
  match k with
  | 0 => 1
  | j+1 => dimensionNat a (j+1)^2 - dimensionNat a j^2

@[simp] theorem candidateDimension_pos (a k : ℕ) : 0 < candidateDimension a k := by
  unfold candidateDimension
  exact_mod_cast Nat.choose_pos (show a+1 ≤ k+a+1 by omega)

theorem candidateDimension_ge_one (a k : ℕ) : 1 ≤ candidateDimension a k := by
  unfold candidateDimension
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.choose_pos (show a+1 ≤ k+a+1 by omega)).ne'

theorem candidateWeight_nonneg (a n k : ℕ) : 0 ≤ candidateWeight a n k := by
  unfold candidateWeight candidateNorm
  exact div_nonneg (by positivity) (mul_nonneg (candidateDimension_pos a n).le (by positivity))

private theorem choose_shift_lower (k r : ℕ) :
    (k : ℝ)^r / (r.factorial : ℝ) ≤ ((k+r).choose r : ℝ) := by
  have hchoose : ((k+r).choose r : ℝ) = shiftedProduct k 1 r / (r.factorial : ℝ) := by
    rw [Nat.cast_choose ℝ (by omega : r ≤ k+r), show k+r-r=k by omega,
      factorial_shift k r]
    field_simp
  rw [hchoose]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold shiftedProduct
  calc
    (k : ℝ)^r = ∏ _j ∈ range r, (k : ℝ) := by simp
    _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) (fun j _ =>
      le_add_of_nonneg_right (by positivity : 0 ≤ ((j : ℝ)+1)*1))

private theorem multiplicity_succ (a j : ℕ) :
    (spectralMultiplicity a (j+1) : ℝ) =
      ((j+1+a).choose a : ℝ) * (candidateDimension a (j+1) + candidateDimension a j) := by
  have hP : dimensionNat a (j+1) = (j+1+a).choose a + dimensionNat a j := by
    unfold dimensionNat
    rw [Nat.choose_succ_succ']
    congr 2
    omega
  have hle : dimensionNat a j ^ 2 ≤ dimensionNat a (j+1) ^ 2 := by
    gcongr
    rw [hP]
    exact Nat.le_add_left _ _
  have hP' : candidateDimension a (j+1) = ((j+1+a).choose a : ℝ) + candidateDimension a j := by
    change (dimensionNat a (j+1) : ℝ) = _ + (dimensionNat a j : ℝ)
    exact_mod_cast hP
  unfold spectralMultiplicity
  rw [Nat.cast_sub hle]
  push_cast
  change candidateDimension a (j+1)^2 - candidateDimension a j^2 = _
  rw [hP']
  ring

theorem spectralMultiplicity_pos (a k : ℕ) : 0 < spectralMultiplicity a k := by
  cases k with
  | zero => simp [spectralMultiplicity]
  | succ j =>
    have h : 0 < ((j+1+a).choose a : ℝ) := by
      exact_mod_cast Nat.choose_pos (show a ≤ j+1+a by omega)
    have hh : 0 < (spectralMultiplicity a (j+1) : ℝ) := by
      rw [multiplicity_succ]
      exact mul_pos h (add_pos (candidateDimension_pos _ _) (candidateDimension_pos _ _))
    exact_mod_cast hh

theorem spectralMultiplicity_strictMono (a : ℕ) : StrictMono (spectralMultiplicity a) := by
  have hDim (j : ℕ) : candidateDimension a j < candidateDimension a (j+1) := by
    have hp : dimensionNat a (j+1) = (j+1+a).choose a + dimensionNat a j := by
      unfold dimensionNat
      rw [Nat.choose_succ_succ']
      congr 2
      omega
    change (dimensionNat a j : ℝ) < (dimensionNat a (j+1) : ℝ)
    exact_mod_cast (show dimensionNat a j < dimensionNat a (j+1) by
      rw [hp]; exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega)))
  apply strictMono_nat_of_lt_succ
  intro k
  cases k with
  | zero =>
    change 1 < spectralMultiplicity a (0+1)
    have h : (1 : ℝ) < (spectralMultiplicity a (0+1) : ℝ) := by
      rw [multiplicity_succ]
      have hc : 1 ≤ ((0+1+a).choose a : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.choose_pos (by omega : a ≤ 0+1+a)).ne'
      have hs : 1 < candidateDimension a (0+1) + candidateDimension a 0 := by
        linarith [candidateDimension_ge_one a (0+1), candidateDimension_ge_one a 0]
      exact hs.trans_le (le_mul_of_one_le_left (zero_le_one.trans hs.le) hc)
    exact_mod_cast h
  | succ j =>
    have h : (spectralMultiplicity a (j+1) : ℝ) < (spectralMultiplicity a (j+1+1) : ℝ) := by
      rw [multiplicity_succ, multiplicity_succ]
      have hc : ((j+1+a).choose a : ℝ) ≤ ((j+1+1+a).choose a : ℝ) := by
        exact_mod_cast Nat.choose_le_choose a (by omega : j+1+a ≤ j+1+1+a)
      have hp : 0 < ((j+1+a).choose a : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : a ≤ j+1+a)
      have hs : candidateDimension a (j+1) + candidateDimension a j <
          candidateDimension a (j+1+1) + candidateDimension a (j+1) :=
        add_lt_add (hDim (j+1)) (hDim j)
      exact (mul_lt_mul_of_pos_left hs hp).trans_le
        (mul_le_mul_of_nonneg_right hc (add_nonneg (candidateDimension_pos _ _).le
          (candidateDimension_pos _ _).le))
    exact_mod_cast h

/-- The degree-`k` spectral multiplicity grows at least as `k^(2*a+1)`. -/
theorem spectralMultiplicity_power_lower (a k : ℕ) (hk : 0 < k) :
    (k : ℝ)^(2*a+1) / ((a.factorial : ℝ) * ((a+1).factorial : ℝ)) ≤
      (spectralMultiplicity a k : ℝ) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [multiplicity_succ]
  have hA := choose_shift_lower (j+1) a
  have hB := choose_shift_lower (j+1) (a+1)
  change _ ≤ ((j+1+a).choose a : ℝ) * _
  have hB' : ((j+1 : ℕ) : ℝ)^(a+1) / ((a+1).factorial : ℝ) ≤
      candidateDimension a (j+1) := by simpa [candidateDimension, Nat.add_assoc] using hB
  calc
    _ = (((j+1 : ℕ) : ℝ)^a / (a.factorial : ℝ)) *
        (((j+1 : ℕ) : ℝ)^(a+1) / ((a+1).factorial : ℝ)) := by
      rw [show 2*a+1 = a+(a+1) by omega, pow_add, div_mul_div_comm]
    _ ≤ _ := mul_le_mul hA (hB'.trans (le_add_of_nonneg_right (candidateDimension_pos _ _).le))
      (by positivity) (by positivity)

noncomputable def spectralBandConstant (a : ℕ) (l : ℝ) : ℝ :=
  l^(2*a+1) / ((a.factorial : ℝ) * ((a+1).factorial : ℝ))

theorem spectralBandConstant_pos (a : ℕ) {l : ℝ} (hl : 0 < l) :
    0 < spectralBandConstant a l := by unfold spectralBandConstant; positivity

theorem spectralMultiplicity_band_lower (a : ℕ) {n k : ℕ} (hn : 0 < n) {l : ℝ}
    (hl : 0 < l) (hk : l ≤ (k : ℝ)/n) :
    spectralBandConstant a l * (n : ℝ)^(2*a+1) ≤ (spectralMultiplicity a k : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk' := (le_div_iff₀ hn').1 hk
  have hk₀ : 0 < k := by exact_mod_cast (mul_pos hl hn').trans_le hk'
  refine le_trans ?_ (spectralMultiplicity_power_lower a k hk₀)
  unfold spectralBandConstant
  rw [div_mul_eq_mul_div, ← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk' _) (by positivity)

theorem candidateDimension_upper (a : ℕ) {n : ℕ} (hn : 0 < n) :
    candidateDimension a n ≤ (2*(n : ℝ))^(a+1) := by
  have h := Nat.choose_add_le_add_one_pow n (a+1)
  have h' : candidateDimension a n ≤ ((n : ℝ)+1)^(a+1) := by
    unfold candidateDimension
    rw [Nat.add_assoc]
    exact_mod_cast h
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  exact h'.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)

end ReflectionEntropy
