import SpectralMultiplicity
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Filter Set
open scoped Topology

namespace ReflectionEntropy

noncomputable def blockEigenvalue (a n k : ℕ) : ℝ :=
  candidateWeight a n k / (spectralMultiplicity a k : ℝ)

noncomputable def probeEntropyScale (a n : ℕ) : ℝ :=
  2 * (Real.log (candidateDimension a n) / Real.log 2)

private theorem log_two_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)

theorem probeEntropyScale_nonneg (a n : ℕ) : 0 ≤ probeEntropyScale a n :=
  mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg (candidateDimension_ge_one a n)) log_two_pos.le)

private theorem candidateWeight_band_upper (a : ℕ) (ha : 0 < a) {l u : ℝ}
    (hl : 0 < l) (hlu : l ≤ u) (hu : u < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, (k : ℝ)/n ∈ Icc l u →
      (n : ℝ) * candidateWeight a n k ≤ C := by
  obtain ⟨C₀,hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_parityDensity a 0 (u := u) hl hu)
  obtain ⟨C₁,hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_parityDensity a 1 (u := u) hl hu)
  let C := max 0 (max C₀ C₁) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [candidateWeight_uniform a ha hl hlu hu 1 zero_lt_one] with n hn k hk hs
  have he := hn k hk hs
  have hη : (n-k)%2=0 ∨ (n-k)%2=1 := by omega
  have h : parityDensity a ((n-k)%2) ((k : ℝ)/n) ≤ max 0 (max C₀ C₁) := by
    rcases hη with hz | ho
    · rw [hz]
      exact (le_abs_self _).trans (((Real.norm_eq_abs _ ▸ hC₀ _ hs).trans
        (le_max_left _ _)).trans (le_max_right _ _))
    · rw [ho]
      exact (le_abs_self _).trans (((Real.norm_eq_abs _ ▸ hC₁ _ hs).trans
        (le_max_right _ _)).trans (le_max_right _ _))
  have hdiff := (le_abs_self _).trans he
  dsimp [C]
  linarith

private theorem bandSurprisal {a n k : ℕ} (hn : 0 < n) {l C : ℝ}
    (hl : 0 < l) (hk : l ≤ (k : ℝ)/n) (hC : 0 < C)
    (hp : (n : ℝ) * candidateWeight a n k ≤ C) (he : 0 < blockEigenvalue a n k) :
    ((2*(a : ℝ)+2) * Real.log (n : ℝ) + Real.log (spectralBandConstant a l / C)) /
        Real.log 2 ≤ -(Real.log (blockEigenvalue a n k) / Real.log 2) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let B := spectralBandConstant a l
  have hB : 0 < B := spectralBandConstant_pos a hl
  have hD : 0 < (spectralMultiplicity a k : ℝ) := by exact_mod_cast spectralMultiplicity_pos a k
  have hD' : B * (n : ℝ)^(2*a+1) ≤ (spectralMultiplicity a k : ℝ) :=
    spectralMultiplicity_band_lower a hn hl hk
  have hP : 0 ≤ candidateWeight a n k := candidateWeight_nonneg a n k
  have he' : blockEigenvalue a n k ≤ C / (B * (n : ℝ)^(2*a+2)) := by
    unfold blockEigenvalue
    apply (div_le_div_iff₀ hD (by positivity)).2
    calc
      _ = (n : ℝ) * candidateWeight a n k * (B * (n : ℝ)^(2*a+1)) := by
        rw [show 2*a+2=2*a+1+1 by omega, pow_succ]
        ring
      _ ≤ _ := mul_le_mul hp hD' (by positivity) hC.le
  have hlog := (Real.log_le_log_iff he (by positivity)).2 he'
  rw [Real.log_div hC.ne' (by positivity), Real.log_mul hB.ne' (by positivity), Real.log_pow] at hlog
  rw [Real.log_div hB.ne' hC.ne']
  rw [← neg_div]
  apply div_le_div_of_nonneg_right _ log_two_pos.le
  push_cast at hlog
  linarith

/-- All positive eigenvalues in a compact degree interval have the needed eventual surprisal. -/
theorem eventually_blockSurprisal (a : ℕ) (ha : 0 < a) {l u : ℝ}
    (hl : 0 < l) (hlu : l ≤ u) (hu : u < 1) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, (k : ℝ)/n ∈ Icc l u → 0 < blockEigenvalue a n k →
      (1-ε)*probeEntropyScale a n ≤ -(Real.log (blockEigenvalue a n k) / Real.log 2) := by
  obtain ⟨C,hC,hP⟩ := candidateWeight_band_upper a ha hl hlu hu
  let r := 2*(a : ℝ)+2
  let b := Real.log (spectralBandConstant a l / C)
  have hr : 0 < r := by dsimp [r]; positivity
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hM : ∀ᶠ n : ℕ in atTop, (1-ε)*r*Real.log 2 - b ≤ ε*r*Real.log (n : ℝ) := by
    have hh := hlog.eventually (eventually_ge_atTop (((1-ε)*r*Real.log 2-b)/(ε*r)))
    exact hh.mono fun _ hn => (div_le_iff₀ (mul_pos hε hr)).1 hn |>.trans_eq (mul_comm _ _)
  filter_upwards [hM, hP, eventually_ge_atTop (1 : ℕ)] with n hn hP' hn' k hk hs he
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn'
  have hdim := (Real.log_le_log_iff (candidateDimension_pos a n) (by positivity)).2
    (candidateDimension_upper a hn')
  rw [Real.log_pow, Real.log_mul (by norm_num) hn₀.ne'] at hdim
  have hScale : probeEntropyScale a n ≤ r*(Real.log 2+Real.log (n : ℝ))/Real.log 2 := by
    unfold probeEntropyScale r
    have hh := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdim log_two_pos.le)
      (show 0 ≤ (2 : ℝ) by norm_num)
    convert hh using 1
    push_cast
    ring
  calc
    _ ≤ (1-ε)*(r*(Real.log 2+Real.log (n : ℝ))/Real.log 2) :=
      mul_le_mul_of_nonneg_left hScale (sub_nonneg.2 hε')
    _ = ((1-ε)*(r*(Real.log 2+Real.log (n : ℝ))))/Real.log 2 := by ring
    _ ≤ (r*Real.log (n : ℝ)+b)/Real.log 2 := by
      apply div_le_div_of_nonneg_right _ log_two_pos.le
      linarith
    _ ≤ _ := bandSurprisal hn' hl hs.1 hC (hP' k hk hs) he

end ReflectionEntropy
