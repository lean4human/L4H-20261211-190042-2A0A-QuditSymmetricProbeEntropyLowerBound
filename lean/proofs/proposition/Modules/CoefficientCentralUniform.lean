import CoefficientStirling
import Mathlib.Order.Filter.AtTopBot.Prod

open Filter Set
open scoped Topology

namespace ReflectionEntropy

private theorem central_quotient_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m H : ℕ, N ≤ m → N ≤ H →
      |scaledCentralBinom m / scaledCentralBinom H - 1| < ε := by
  let T : Filter (ℕ × ℕ) := (atTop : Filter ℕ) ×ˢ atTop
  let L := (Real.sqrt Real.pi)⁻¹
  have hL : L ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h₁ : Tendsto (fun p : ℕ × ℕ => scaledCentralBinom p.1) T (𝓝 L) :=
    tendsto_scaledCentralBinom.comp tendsto_fst
  have h₂ : Tendsto (fun p : ℕ × ℕ => scaledCentralBinom p.2) T (𝓝 L) :=
    tendsto_scaledCentralBinom.comp tendsto_snd
  have h := h₁.div h₂ hL
  rw [div_self hL, Metric.tendsto_nhds] at h
  have hE : ∀ᶠ p : ℕ × ℕ in T, |scaledCentralBinom p.1 / scaledCentralBinom p.2 - 1| < ε := by
    simpa only [Real.dist_eq, Pi.div_apply] using h ε hε
  change (∀ᶠ p : ℕ × ℕ in (atTop : Filter ℕ) ×ˢ atTop, _) at hE
  rw [prod_atTop_atTop_eq, eventually_atTop_prod_self] at hE
  exact hE

private theorem central_root_error {n k m η : ℕ} {c u : ℝ}
    (hn : 0 < (n : ℝ)) (hk : (k : ℝ) ≤ n*u) (hu : u < 1)
    (hc : 0 < c) (hcm : c*n ≤ (m : ℝ)) (hrel : (n : ℝ) = k + 2*m + η) :
    let x := ((k : ℝ)+m)/m
    let y := (1+(k : ℝ)/n)/(1-(k : ℝ)/n)
    Real.sqrt x ≤ 1+1/c ∧ |Real.sqrt x - Real.sqrt y| ≤ (η : ℝ)/(c*(1-u)*n) := by
  dsimp only
  have hm : 0 < (m : ℝ) := (mul_pos hc hn).trans_le hcm
  have hkn : (k : ℝ) ≤ n := hk.trans (by nlinarith)
  have hnk : 0 < (n : ℝ)-k := by nlinarith
  let x := ((k : ℝ)+m)/m
  let y := ((n : ℝ)+k)/(n-k)
  have hy : (1+(k : ℝ)/n)/(1-(k : ℝ)/n) = y := by
    dsimp [y]
    field_simp [hn.ne', hnk.ne']
  rw [hy]
  change Real.sqrt x ≤ 1+1/c ∧ |Real.sqrt x - Real.sqrt y| ≤ _
  have hx₁ : 1 ≤ x := by
    exact (le_div_iff₀ hm).2 (by simp)
  have hy₁ : 1 ≤ y := by
    exact (le_div_iff₀ hnk).2 (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hxy : x-y = (η : ℝ)*k / ((m : ℝ)*(n-k)) := by
    dsimp [x, y]
    field_simp [hm.ne', hnk.ne']
    rw [hrel]
    ring
  have hxy' : 0 ≤ x-y := by rw [hxy]; positivity
  have hxB : x ≤ 1+1/c := by
    dsimp [x]
    apply (div_le_iff₀ hm).2
    have h : (n : ℝ) ≤ m/c := (le_div_iff₀ hc).2 (by simpa only [mul_comm] using hcm)
    rw [add_mul, one_mul, one_div_mul_eq_div]
    linarith
  have hsx : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx₁
  have hsy : 1 ≤ Real.sqrt y := by simpa using Real.sqrt_le_sqrt hy₁
  have hroot : 0 ≤ Real.sqrt x - Real.sqrt y :=
    sub_nonneg.2 (Real.sqrt_le_sqrt (sub_nonneg.1 hxy'))
  constructor
  · have h := Real.sq_sqrt (zero_le_one.trans hx₁)
    nlinarith [mul_nonneg (sub_nonneg.2 hsx) (Real.sqrt_nonneg x)]
  · rw [abs_of_nonneg hroot]
    have h₀ : Real.sqrt x - Real.sqrt y ≤ x-y := by
      have h := mul_le_mul_of_nonneg_right (show 1 ≤ Real.sqrt x+Real.sqrt y by linarith) hroot
      rw [one_mul, add_mul, mul_sub, mul_sub, ← sq, mul_comm (Real.sqrt y) (Real.sqrt x),
        ← sq, Real.sq_sqrt (zero_le_one.trans hx₁), Real.sq_sqrt (zero_le_one.trans hy₁)] at h
      linarith
    refine h₀.trans ?_
    rw [hxy]
    apply (div_le_div_iff₀ (mul_pos hm hnk) (by positivity)).2
    have h₁ : (k : ℝ) * (c*(1-u)*n) ≤ (m : ℝ)*(n-k) := by
      have hh : c*((k : ℝ)*(1-u)) ≤ c*((n : ℝ)-k) := by
        apply mul_le_mul_of_nonneg_left _ hc.le
        nlinarith [mul_le_mul_of_nonneg_right hkn (sub_nonneg.2 hu.le)]
      calc
        _ = (n : ℝ) * (c*((k : ℝ)*(1-u))) := by ring
        _ ≤ (n : ℝ) * (c*((n : ℝ)-k)) := mul_le_mul_of_nonneg_left hh hn.le
        _ = (c*(n : ℝ))*((n : ℝ)-k) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcm hnk.le
    nlinarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) η)]

/-- Uniform convergence of the central-binomial factor on an interior compact interval. -/
theorem centralBinom_ratio_uniform (η : ℕ) {l u : ℝ} (hu : u < 1) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k m : ℕ, n = k + 2*m + η → (k : ℝ)/n ∈ Icc l u →
      |(4 : ℝ)^k * (m.centralBinom : ℝ) / ((k+m).centralBinom : ℝ) -
        Real.sqrt ((1+(k : ℝ)/n)/(1-(k : ℝ)/n))| ≤ ε := by
  intro ε hε
  let c := (1-u)/4
  have hc : 0 < c := by dsimp [c]; linarith
  obtain ⟨M, hM⟩ := central_quotient_uniform (show 0 < ε/(2*(1+1/c)) by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (((M : ℝ)+η+1) / c)
  have hL := tendsto_const_div_atTop_nhds_zero_nat ((η : ℝ)/(c*(1-u)))
  filter_upwards [eventually_ge_atTop (max (1 : ℕ) N), hL.eventually (Iio_mem_nhds (half_pos hε))]
    with n hn hnε k m hrel hs
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (le_max_left 1 N).trans hn
  have hN' : (N : ℝ) ≤ n := by exact_mod_cast (le_max_right 1 N).trans hn
  have hη' := (div_lt_iff₀ hc).1 (hN.trans_le hN')
  have hk := (div_le_iff₀ hn').1 hs.2
  have hrel' : (n : ℝ) = k + 2*m + η := by exact_mod_cast hrel
  have hcm : c*(n : ℝ) ≤ m := by dsimp [c] at hη' ⊢; linarith [Nat.cast_nonneg (α := ℝ) M]
  have hMm : M ≤ m := by
    have h : (M : ℝ) ≤ m := by linarith [Nat.cast_nonneg (α := ℝ) η]
    exact_mod_cast h
  have hm : 0 < m := by
    have h : 0 < (m : ℝ) := (mul_pos hc hn').trans_le hcm
    exact_mod_cast h
  obtain ⟨hrootB, hrootErr⟩ := central_root_error hn' (by simpa only [mul_comm] using hk) hu hc hcm hrel'
  let x := Real.sqrt (((k : ℝ)+m)/m)
  let y := Real.sqrt ((1+(k : ℝ)/n)/(1-(k : ℝ)/n))
  have hx : Real.sqrt ((k + m : ℕ) : ℝ) / Real.sqrt m = x := by
    unfold x
    rw [Real.sqrt_div (by positivity), Nat.cast_add]
  rw [centralBinom_ratio_eq k m hm, hx]
  change |(scaledCentralBinom m / scaledCentralBinom (k+m)) * x - y| ≤ ε
  have h := hM m (k+m) hMm (hMm.trans (Nat.le_add_left m k))
  have hX : 0 ≤ x := Real.sqrt_nonneg _
  have hMul : |(scaledCentralBinom m / scaledCentralBinom (k+m) - 1)*x| ≤ ε/2 := by
    rw [abs_mul, abs_of_nonneg hX]
    calc
      _ ≤ (ε/(2*(1+1/c)))*x := mul_le_mul_of_nonneg_right h.le hX
      _ ≤ (ε/(2*(1+1/c)))*(1+1/c) := mul_le_mul_of_nonneg_left hrootB (by positivity)
      _ = ε/2 := by field_simp
  have hsmall : |x - y| ≤ ε/2 := by
    apply hrootErr.trans
    rw [← div_div]
    exact hnε.le
  rw [show (scaledCentralBinom m / scaledCentralBinom (k+m))*x-y =
      (scaledCentralBinom m / scaledCentralBinom (k+m) - 1)*x + (x-y) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hMul hsmall).trans_eq (by ring))

end ReflectionEntropy
