import PrefactorUniform
import ParitySpectrum

open Filter Set
open scoped Topology

namespace ReflectionEntropy

private theorem product_square_error {A A₀ B B₀ C C₀ M E : ℝ}
    (hM : 1 ≤ M) (hE : 0 ≤ E) (hE' : E ≤ 1)
    (hA₀ : |A₀| ≤ M) (hB₀ : |B₀| ≤ M) (hC₀ : |C₀| ≤ M)
    (hA : |A-A₀| ≤ E) (hB : |B-B₀| ≤ E) (hC : |C-C₀| ≤ E) :
    |A*B*C^2-A₀*B₀*C₀^2| ≤ 15*M^3*E := by
  have hM' : 0 ≤ M := by linarith
  have hBound {x y : ℝ} (h₁ : |x-y| ≤ E) (h₂ : |y| ≤ M) : |x| ≤ 2*M := by
    calc
      |x| = |(x-y)+y| := by ring_nf
      _ ≤ |x-y|+|y| := abs_add_le _ _
      _ ≤ 2*M := by linarith
  have hBb := hBound hB hB₀
  have hCb := hBound hC hC₀
  have hsq : C^2 ≤ (2*M)^2 := by
    rw [← sq_abs C]
    exact pow_le_pow_left₀ (abs_nonneg _) hCb 2
  have hSum : |C+C₀| ≤ 3*M :=
    (abs_add_le _ _).trans (by linarith)
  have hDiff : |C^2-C₀^2| ≤ 3*M*E := by
    rw [show C^2-C₀^2 = (C-C₀)*(C+C₀) by ring, abs_mul]
    exact (mul_le_mul hC hSum (abs_nonneg _) hE).trans_eq (by ring)
  have h₁ : |(A-A₀)*B*C^2| ≤ 8*M^3*E := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg C)]
    calc
      _ ≤ (E*(2*M))*(2*M)^2 := by
        exact mul_le_mul (mul_le_mul hA hBb (abs_nonneg _) hE) hsq (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have h₂ : |A₀*(B-B₀)*C^2| ≤ 4*M^3*E := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg C)]
    calc
      _ ≤ (M*E)*(2*M)^2 := by
        exact mul_le_mul (mul_le_mul hA₀ hB (abs_nonneg _) hM') hsq (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have h₃ : |A₀*B₀*(C^2-C₀^2)| ≤ 3*M^3*E := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (M*M)*(3*M*E) := by
        exact mul_le_mul (mul_le_mul hA₀ hB₀ (abs_nonneg _) hM') hDiff (abs_nonneg _) (by positivity)
      _ = _ := by ring
  rw [show A*B*C^2-A₀*B₀*C₀^2 =
      ((A-A₀)*B*C^2 + A₀*(B-B₀)*C^2) + A₀*B₀*(C^2-C₀^2) by ring]
  apply (abs_add_le _ _).trans
  exact (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq (by ring)

private theorem continuousOn_centralLimit {l u : ℝ} (hu : u < 1) :
    ContinuousOn (fun s : ℝ => Real.sqrt ((1+s)/(1-s))) (Icc l u) :=
  Real.continuous_sqrt.comp_continuousOn
    ((continuous_const.add continuous_id).continuousOn.div
      (continuous_const.sub continuous_id).continuousOn
      (fun s hs => show 1-s ≠ 0 from (sub_pos.2 (hs.2.trans_lt hu)).ne'))

private theorem continuousOn_prefactorLimit (a η : ℕ) {l u : ℝ} (hl : 0 < l) :
    ContinuousOn (fun s : ℝ => candidatePrefactor a η s 0) (Icc l u) :=
  (continuousOn_candidatePrefactor a η (u := u) hl).comp
    (continuous_id.prodMk continuous_const).continuousOn
    (fun s hs => ⟨hs, le_rfl, by positivity⟩)

/-- Uniform compact profile for the explicit finite spectrum, along the stated parity. -/
theorem candidateWeight_uniform_of_parity (a η : ℕ) (ha : 0 < a) (hη : η < 2) {l u : ℝ}
    (hl : 0 < l) (hlu : l ≤ u) (hu : u < 1) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k m : ℕ, n = k+2*m+η → (k : ℝ)/n ∈ Icc l u →
      |(n : ℝ)*candidateWeight a n k - parityDensity a η ((k : ℝ)/n)| ≤ ε := by
  intro ε hε
  let A₀ := fun s : ℝ => candidatePrefactor a η s 0
  let B₀ := fun s : ℝ => Real.sqrt ((1+s)/(1-s))
  let C₀ := fun s : ℝ => if η = 0 then parityEven a (parityRatio s) else parityOdd a (parityRatio s)
  obtain ⟨A_bound,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_prefactorLimit a η (u := u) hl)
  obtain ⟨B_bound,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_centralLimit (l := l) hu)
  obtain ⟨C_bound,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_parityAmplitude a η hl hu)
  let M := max 1 (max A_bound (max B_bound C_bound))
  have hM : 1 ≤ M := le_max_left _ _
  have hM' : 0 < M := zero_lt_one.trans_le hM
  let E := min 1 (ε/(15*M^3))
  have hE : 0 < E := lt_min zero_lt_one (by positivity)
  have hE' : E ≤ 1 := min_le_left _ _
  have hEε : 15*M^3*E ≤ ε := by
    have hd : 0 < 15*M^3 := by positivity
    exact (le_div_iff₀ hd).1 (min_le_right 1 (ε/(15*M^3))) |>.trans_eq' (mul_comm _ _)
  filter_upwards [candidatePrefactor_uniform a η (u := u) hl E hE,
    centralBinom_ratio_uniform η (l := l) hu E hE, finiteCoefficient_uniform a η ha hl hlu hu E hE,
    eventually_ge_atTop (1 : ℕ)] with n hAf hBf hCf hn k m hrel hs
  let s := (k : ℝ)/n
  have h₀ : |A₀ s| ≤ M := (by simpa only [A₀, Real.norm_eq_abs] using hA s hs : |A₀ s| ≤ A_bound).trans
    ((le_max_left _ _).trans (le_max_right _ _))
  have h₁ : |B₀ s| ≤ M := (by simpa only [B₀, Real.norm_eq_abs] using hB s hs : |B₀ s| ≤ B_bound).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have h₂ : |C₀ s| ≤ M := (by simpa only [C₀, Real.norm_eq_abs] using hC s hs : |C₀ s| ≤ C_bound).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hCoefficient := hCf k m hrel hs
  rw [coefficientLimit_eq_parity a η ha hη (hl.trans_le hs.1) (hs.2.trans_lt hu)] at hCoefficient
  rw [candidateWeight_regroup hn hrel hη,
    ← candidateLimit_eq_parityDensity a η (hl.trans_le hs.1) (hs.2.trans_lt hu)]
  exact (product_square_error hM hE.le hE' h₀ h₁ h₂ (hAf s hs) (hBf k m hrel hs) hCoefficient).trans hEε

/-- The literal `hApprox` premise of `tendsto_spectrumBulk` for the candidate spectrum. -/
theorem candidateWeight_uniform (a : ℕ) (ha : 0 < a) {l u : ℝ}
    (hl : 0 < l) (hlu : l ≤ u) (hu : u < 1) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, (k : ℝ)/n ∈ Icc l u →
      |(n : ℝ)*candidateWeight a n k - parityDensity a ((n-k)%2) ((k : ℝ)/n)| ≤ ε := by
  intro ε hε
  filter_upwards [candidateWeight_uniform_of_parity a 0 ha (by decide) hl hlu hu ε hε,
    candidateWeight_uniform_of_parity a 1 ha (by decide) hl hlu hu ε hε] with n hf₀ hf₁ k hk hs
  have hrel : n = k+2*((n-k)/2)+(n-k)%2 := by omega
  have hη : (n-k)%2 = 0 ∨ (n-k)%2 = 1 := by omega
  rcases hη with hz | ho
  · rw [hz]
    exact hf₀ k ((n-k)/2) (by omega) hs
  · rw [ho]
    exact hf₁ k ((n-k)/2) (by omega) hs

theorem tendsto_candidateSpectrumBulk (a : ℕ) (ha : 0 < a) {l u : ℝ}
    (hl : 0 < l) (hlu : l ≤ u) (hu : u < 1) :
    Tendsto (fun n => spectrumBulk (candidateWeight a) n l u) atTop
      (𝓝 (∫ s in l..u, bulkDensity a s)) :=
  tendsto_spectrumBulk (candidateWeight a) a hl hlu hu (candidateWeight_uniform a ha hl hlu hu)

theorem eventually_candidateSpectrumBulk_ge (a : ℕ) (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ l u : ℝ, 0 < l ∧ l ≤ u ∧ u < 1 ∧ ∀ᶠ n : ℕ in atTop,
      1 - ε ≤ spectrumBulk (candidateWeight a) n l u :=
  eventually_spectrumBulk_ge (candidateWeight a) a (candidateWeight_uniform a ha) hε

end ReflectionEntropy
