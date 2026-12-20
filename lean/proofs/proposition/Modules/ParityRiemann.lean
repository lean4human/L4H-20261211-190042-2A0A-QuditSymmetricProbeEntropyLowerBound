import ParityIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UniformSpace.HeineCantor

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace ReflectionEntropy

/-- Sampling location for degree `2*j+η`. -/
noncomputable def parityPoint (η n j : ℕ) : ℝ := (2 * (j : ℝ) + η) / n

noncomputable def parityStart (η n : ℕ) (l : ℝ) : ℕ := ⌈((n : ℝ) * l - η) / 2⌉₊

noncomputable def parityStop (η n : ℕ) (u : ℝ) : ℕ := ⌊((n : ℝ) * u - η) / 2⌋₊ + 1

private theorem parityPoint_sub (η n j : ℕ) :
    parityPoint η n (j + 1) - parityPoint η n j = 2 / n := by
  simp only [parityPoint, Nat.cast_add, Nat.cast_one]
  rw [← sub_div]
  ring

private theorem parityPoint_mono (η n : ℕ) : Monotone (parityPoint η n) := by
  intro j k hjk
  unfold parityPoint
  gcongr

private theorem abs_integral_sub_sample_le {f : ℝ → ℝ} (hf : Continuous f)
    {l u E : ℝ} (hlu : l ≤ u) (h : ∀ x ∈ Icc l u, |f l - f x| ≤ E) :
    |(u - l) * f l - (∫ x in l..u, f x)| ≤ E * (u - l) := by
  have h₀ := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x => f l - f x) (a := l) (b := u) (C := E) (by
      intro x hx
      rw [uIoc_of_le hlu] at hx
      rw [Real.norm_eq_abs]
      exact h x ⟨hx.1.le, hx.2⟩)
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hlu)] at h₀
  exact h₀

theorem sum_mul_mesh (η n : ℕ) {m p : ℕ} (hmp : m ≤ p) (E : ℝ) :
    (∑ _j ∈ Finset.Ico m p, E * (2 / (n : ℝ))) =
      E * (parityPoint η n p - parityPoint η n m) := by
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, parityPoint]
  rw [Nat.cast_sub hmp, ← sub_div]
  ring

private theorem parity_sum_error {f : ℝ → ℝ} (hf : Continuous f)
    {η n m p : ℕ} (hmp : m ≤ p) {E : ℝ}
    (h : ∀ j ∈ Finset.Ico m p, ∀ x ∈ Icc (parityPoint η n j) (parityPoint η n (j+1)),
      |f (parityPoint η n j) - f x| ≤ E) :
    |(∑ j ∈ Finset.Ico m p, (2 / (n : ℝ)) * f (parityPoint η n j)) -
        (∫ x in parityPoint η n m..parityPoint η n p, f x)| ≤
      E * (parityPoint η n p - parityPoint η n m) := by
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico hmp
    (fun j _ => hf.intervalIntegrable (parityPoint η n j) (parityPoint η n (j+1))),
    ← Finset.sum_sub_distrib, ← sum_mul_mesh η n hmp]
  calc
    _ ≤ ∑ j ∈ Finset.Ico m p,
        |(2 / (n : ℝ)) * f (parityPoint η n j) -
          (∫ x in parityPoint η n j..parityPoint η n (j+1), f x)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [← parityPoint_sub η n j]
      exact abs_integral_sub_sample_le hf (parityPoint_mono η n j.le_succ) (h j hj)

theorem parity_endpoints (η n : ℕ) {l u : ℝ} (hlu : l ≤ u) (hn : 0 < n)
    (hmin : (η : ℝ) ≤ n * l) :
    let m := parityStart η n l
    let p := parityStop η n u
    m ≤ p ∧ l ≤ parityPoint η n m ∧ parityPoint η n m ≤ l + 2 / n ∧
      u ≤ parityPoint η n p ∧ parityPoint η n p ≤ u + 2 / n := by
  dsimp only [parityStart, parityStop]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hL : 0 ≤ ((n : ℝ) * l - η) / 2 := by linarith
  have hU : 0 ≤ ((n : ℝ) * u - η) / 2 := by nlinarith
  have hm := Nat.le_ceil (((n : ℝ) * l - η) / 2)
  have hm' := (Nat.ceil_lt_add_one hL).le
  have hp := (Nat.lt_floor_add_one (((n : ℝ) * u - η) / 2)).le
  have hp' := Nat.floor_le hU
  refine ⟨(Nat.ceil_mono (show ((n : ℝ)*l - η)/2 ≤ (n*u-η)/2 by nlinarith)).trans
    (Nat.ceil_le_floor_add_one _), ?_, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ hn').2
    linarith
  · apply (div_le_iff₀ hn').2
    rw [add_mul, div_mul_cancel₀ _ hn'.ne']
    linarith
  · apply (le_div_iff₀ hn').2
    push_cast
    linarith
  · apply (div_le_iff₀ hn').2
    rw [add_mul, div_mul_cancel₀ _ hn'.ne']
    push_cast
    linarith

/-- The ceiling/floor range selects exactly the points in the closed sampling interval. -/
theorem mem_parityGrid_iff (η n j : ℕ) {l u : ℝ} (hn : 0 < n)
    (hlu : l ≤ u) (hmin : (η : ℝ) ≤ n * l) :
    j ∈ Finset.Ico (parityStart η n l) (parityStop η n u) ↔ parityPoint η n j ∈ Icc l u := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hU : 0 ≤ ((n : ℝ) * u - η) / 2 := by nlinarith
  simp only [Finset.mem_Ico, parityStart, parityStop, Nat.lt_succ_iff, Nat.ceil_le,
    Nat.le_floor_iff hU, mem_Icc, parityPoint, div_le_iff₀, le_div_iff₀ hn', hn',
    (by norm_num : (0 : ℝ) < 2)]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem parity_point_eventually (η : ℕ) {l : ℝ} (hl : 0 < l) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ (η : ℝ) ≤ n * l := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((η : ℝ) / l)
  filter_upwards [eventually_ge_atTop (max (1 : ℕ) N)] with n hn
  have hle : (N : ℝ) ≤ n := by exact_mod_cast (le_max_right 1 N).trans hn
  exact ⟨(le_max_left 1 N).trans hn, ((div_lt_iff₀ hl).1 (hN.trans_le hle)).le⟩

/-- Parity-offset Riemann sums with the natural mesh `2/n`. -/
theorem tendsto_parity_riemann (η : ℕ) {f : ℝ → ℝ} {l u : ℝ} (hl : 0 < l)
    (hlu : l ≤ u) (hf : ContinuousOn f (Icc l u)) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.Ico (parityStart η n l) (parityStop η n u),
      (2 / (n : ℝ)) * f (parityPoint η n j)) atTop (𝓝 (∫ x in l..u, f x)) := by
  let F := IccExtend hlu (f ∘ Subtype.val)
  have hF : Continuous F := continuous_IccExtend_iff.2 hf.domRestrict
  have hEq : ∀ x ∈ Icc l u, F x = f x := fun x hx => IccExtend_of_mem hlu _ hx
  have hInt : (∫ x in l..u, F x) = ∫ x in l..u, f x :=
    intervalIntegral.integral_congr (uIcc_of_le hlu ▸ hEq)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  let B := max C 0
  have hB : 0 ≤ B := le_max_right _ _
  have hBounds (x : ℝ) : ‖F x‖ ≤ B :=
    (hC _ (projIcc l u hlu x).2).trans (le_max_left _ _)
  rw [← hInt, Metric.tendsto_nhds]
  intro ε hε
  let E := ε / (2 * (u - l + 1))
  have hlen : 0 < u - l + 1 := by linarith
  have hE : 0 < E := by positivity
  have hExt : UniformContinuousOn F (Icc l (u + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hF.continuousOn
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.1 hExt E hE
  have hmesh := tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)
  have hlim : ∀ᶠ n : ℕ in atTop,
      2 / (n : ℝ) < min δ (min 1 (ε / (4 * (B + 1)))) :=
    hmesh.eventually (Iio_mem_nhds (lt_min hδ (lt_min zero_lt_one (by positivity))))
  filter_upwards [parity_point_eventually η hl, hlim] with n hn hsmall
  obtain ⟨hn, hmin⟩ := hn
  let m := parityStart η n l
  let p := parityStop η n u
  let x := parityPoint η n
  obtain ⟨hmp, hlx, hlx', hux, hux'⟩ := parity_endpoints η n hlu hn hmin
  have hmeshδ := (lt_min_iff.1 hsmall).1
  have hmesh1 := (lt_min_iff.1 (lt_min_iff.1 hsmall).2).1
  have hmeshε := (lt_min_iff.1 (lt_min_iff.1 hsmall).2).2
  have heq : (∑ j ∈ Finset.Ico m p, (2 / (n : ℝ)) * f (x j)) =
      ∑ j ∈ Finset.Ico m p, (2 / (n : ℝ)) * F (x j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hEq _ ((mem_parityGrid_iff η n j hn hlu hmin).1 hj)]
  have hErr := parity_sum_error hF hmp (E := E) (by
    intro j hj y hy
    have hd : dist (x j) y < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hy.1)]
      exact (sub_le_sub_right hy.2 _).trans_lt ((parityPoint_sub η n j).symm ▸ hmeshδ)
    have hj' := Finset.mem_Ico.1 hj
    have hlow : l ≤ x j := hlx.trans (parityPoint_mono η n hj'.1)
    have hhigh : x (j + 1) ≤ u + 1 :=
      (parityPoint_mono η n hj'.2).trans (by linarith)
    exact by simpa only [Real.dist_eq] using
      (hclose (x j) ⟨hlow, (parityPoint_mono η n (Nat.le_succ j)).trans hhigh⟩
        y ⟨hlow.trans hy.1, hy.2.trans hhigh⟩ hd).le)
  have hEnds : |(∫ z in x m..x p, F z) - (∫ z in l..u, F z)| ≤ 2 * B * (2 / (n : ℝ)) := by
    have hb (v w : ℝ) : |∫ z in v..w, F z| ≤ B * |w - v| := by
      simpa only [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_of_norm_le_const (fun z _ => hBounds z) :
          ‖∫ z in v..w, F z‖ ≤ B * |w - v|)
    have he : (∫ z in x m..x p, F z) - (∫ z in l..u, F z) =
        (∫ z in u..x p, F z) - (∫ z in l..x m, F z) := by
      have h₁ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hF.intervalIntegrable l (x m)) (hF.intervalIntegrable (x m) (x p))
      have h₂ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hF.intervalIntegrable l u) (hF.intervalIntegrable u (x p))
      linarith
    rw [he]
    calc
      _ ≤ |∫ z in u..x p, F z| + |∫ z in l..x m, F z| := abs_sub _ _
      _ ≤ B * |x p - u| + B * |x m - l| := add_le_add (hb _ _) (hb _ _)
      _ ≤ _ := by
        rw [abs_of_nonneg (sub_nonneg.2 hux), abs_of_nonneg (sub_nonneg.2 hlx)]
        nlinarith [mul_le_mul_of_nonneg_left (show x p - u ≤ 2 / (n : ℝ) by linarith) hB,
          mul_le_mul_of_nonneg_left (show x m - l ≤ 2 / (n : ℝ) by linarith) hB]
  change dist (∑ j ∈ Finset.Ico m p, (2 / (n : ℝ)) * f (x j)) _ < ε
  rw [heq, Real.dist_eq]
  apply (abs_sub_le _ (∫ z in x m..x p, F z) _).trans_lt
  have hErr' : E * (x p - x m) ≤ ε / 2 := by
    calc
      _ ≤ E * (u - l + 1) := mul_le_mul_of_nonneg_left (by linarith) hE.le
      _ = _ := by dsimp [E]; field_simp
  have hEnds' : 2 * B * (2 / (n : ℝ)) < ε / 2 := by
    have h := (lt_div_iff₀ (show 0 < 4 * (B + 1) by positivity)).1 hmeshε
    nlinarith [show 0 < 2 / (n : ℝ) by positivity]
  exact add_lt_add_of_le_of_lt (hErr.trans hErr') (hEnds.trans_lt hEnds') |>.trans_eq (by ring)

end ReflectionEntropy
