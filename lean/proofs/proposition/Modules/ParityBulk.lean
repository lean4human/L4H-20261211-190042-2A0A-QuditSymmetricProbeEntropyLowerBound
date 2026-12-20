import ParityRiemann
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace ReflectionEntropy

noncomputable def paritySampleMass (p : ℕ → ℕ → ℝ) (η n : ℕ) (l u : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico (parityStart η n l) (parityStop η n u), p n (2 * j + η)

/-- Uniform `n*p` errors transfer to the grid mass with the factor `1/2`. -/
theorem tendsto_parity_sampleMass (p : ℕ → ℕ → ℝ) (η : ℕ) {f : ℝ → ℝ} {l u : ℝ}
    {L : Filter ℕ} (hL : L ≤ atTop)
    (hl : 0 < l) (hlu : l ≤ u) (hf : ContinuousOn f (Icc l u))
    (hApprox : ∀ ε > 0, ∀ᶠ n : ℕ in L, ∀ j, parityPoint η n j ∈ Icc l u →
      |(n : ℝ) * p n (2 * j + η) - f (parityPoint η n j)| ≤ ε) :
    Tendsto (fun n => paritySampleMass p η n l u) L (𝓝 ((∫ s in l..u, f s) / 2)) := by
  have hBase := ((tendsto_parity_riemann η hl hlu hf).mono_left hL).div_const 2
  rw [Metric.tendsto_nhds] at hBase ⊢
  intro ε hε
  let E := ε / (u - l + 1)
  have hE : 0 < E := div_pos hε (by linarith)
  have hmesh : ∀ᶠ n : ℕ in atTop, 2 / (n : ℝ) < 1 :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [hBase (ε / 2) (half_pos hε), hApprox E hE,
    hL (parity_point_eventually η hl), hL hmesh] with n hBase' hApprox' hn hmesh'
  obtain ⟨hn, hmin⟩ := hn
  obtain ⟨hmp, hleft, _, _, hright⟩ := parity_endpoints η n hlu hn hmin
  let grid := Finset.Ico (parityStart η n l) (parityStop η n u)
  let S := (∑ j ∈ grid, (2 / (n : ℝ)) * f (parityPoint η n j)) / 2
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hEq : paritySampleMass p η n l u - S =
      ∑ j ∈ grid, |(n : ℝ)|⁻¹ * ((n : ℝ) * p n (2 * j + η) - f (parityPoint η n j)) := by
    have habs : |(n : ℝ)| = n := abs_of_nonneg (Nat.cast_nonneg _)
    rw [habs]
    unfold paritySampleMass S grid
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    field_simp [hn']
  have hDiff : dist (paritySampleMass p η n l u) S ≤ ε / 2 := by
    rw [Real.dist_eq, hEq]
    calc
      _ ≤ ∑ j ∈ grid, |(n : ℝ)|⁻¹ * E := by
        apply (Finset.abs_sum_le_sum_abs ..).trans
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (abs_nonneg _))]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hApprox' j ((mem_parityGrid_iff η n j hn hlu hmin).1 hj)
      _ = (E / 2) * (parityPoint η n (parityStop η n u) -
          parityPoint η n (parityStart η n l)) := by
        rw [← sum_mul_mesh η n hmp, abs_of_nonneg (Nat.cast_nonneg n)]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ ε / 2 := by
        calc
          _ ≤ (E / 2) * (u - l + 1) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
          _ = _ := by dsimp [E]; field_simp
  exact (dist_triangle _ S _).trans_lt
    ((add_lt_add_of_le_of_lt hDiff hBase').trans_eq (by ring))

theorem continuousOn_parityAmplitude (a η : ℕ) {l u : ℝ} (hl : 0 < l) (hu : u < 1) :
    ContinuousOn (fun s => if η = 0 then parityEven a (parityRatio s)
        else parityOdd a (parityRatio s)) (Icc l u) := by
  have h0 (s : ℝ) (hs : s ∈ Icc l u) : 0 < s := hl.trans_le hs.1
  have h1 (s : ℝ) (hs : s ∈ Icc l u) : s < 1 := hs.2.trans_lt hu
  have hr0 (s : ℝ) (hs : s ∈ Icc l u) : 0 < parityRatio s := by
    unfold parityRatio
    exact Real.sqrt_pos.2 (div_pos (by linarith [h1 s hs]) (by linarith [h0 s hs]))
  have hr1 (s : ℝ) (hs : s ∈ Icc l u) : parityRatio s < 1 := by
    unfold parityRatio
    apply (Real.sqrt_lt' zero_lt_one).2
    rw [one_pow, div_lt_one (by linarith [h0 s hs])]
    linarith [h0 s hs]
  have hRoot : ContinuousOn parityRatio (Icc l u) := by
    unfold parityRatio
    exact Real.continuous_sqrt.comp_continuousOn
      ((continuous_const.sub continuous_id).continuousOn.div
        (continuous_const.add continuous_id).continuousOn (fun s hs => by linarith [h0 s hs]))
  have hPlus : ContinuousOn (fun s => ((1 + parityRatio s) ^ a)⁻¹) (Icc l u) :=
    ((continuousOn_const.add hRoot).pow a).inv₀
      (fun s hs => pow_ne_zero _ (show 1 + parityRatio s ≠ 0 by linarith [hr0 s hs]))
  have hMinus : ContinuousOn (fun s => ((1 - parityRatio s) ^ a)⁻¹) (Icc l u) :=
    ((continuousOn_const.sub hRoot).pow a).inv₀
      (fun s hs => pow_ne_zero _ (show 1 - parityRatio s ≠ 0 by linarith [hr1 s hs]))
  split_ifs
  · exact (hMinus.add hPlus).div_const _
  · exact (hMinus.sub hPlus).div (continuousOn_const.mul hRoot)
      (fun s hs => mul_ne_zero (by norm_num) (hr0 s hs).ne')

theorem continuousOn_parityDensity (a η : ℕ) {l u : ℝ} (hl : 0 < l) (hu : u < 1) :
    ContinuousOn (parityDensity a η) (Icc l u) := by
  have hParity := continuousOn_parityAmplitude a η hl hu
  have h0 (s : ℝ) (hs : s ∈ Icc l u) : 0 < s := hl.trans_le hs.1
  have h1 (s : ℝ) (hs : s ∈ Icc l u) : s < 1 := hs.2.trans_lt hu
  have hP : ContinuousOn (fun s : ℝ => (1 - s) ^ ((η : ℝ) - 1 / 2)) (Icc l u) :=
    (continuous_const.sub continuous_id).continuousOn.rpow_const
      (fun s hs => Or.inl (show 1 - s ≠ 0 by linarith [h1 s hs]))
  have hQ : ContinuousOn (fun s : ℝ => (1 + s) ^ ((η : ℝ) + (a : ℝ) + 1 / 2)) (Icc l u) :=
    (continuous_const.add continuous_id).continuousOn.rpow_const
      (fun s hs => Or.inl (show 1 + s ≠ 0 by linarith [h0 s hs]))
  unfold parityDensity
  exact (((continuousOn_const.mul (continuous_id.pow (2 * a + 1)).continuousOn).mul hP).div
    hQ (fun s hs => (Real.rpow_pos_of_pos (by linarith [h0 s hs]) _).ne')).mul (hParity.pow 2)

theorem tendsto_parity_average (p : ℕ → ℕ → ℝ) (a : ℕ) {l u : ℝ}
    (hl : 0 < l) (hlu : l ≤ u) (hu : u < 1) (r : ℕ → ℕ → ℝ → ℝ)
    (h0 : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ j, parityPoint 0 n j ∈ Icc l u →
      |(n : ℝ) * p n (2 * j) - r n 0 (parityPoint 0 n j)| ≤ ε)
    (h1 : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ j, parityPoint 1 n j ∈ Icc l u →
      |(n : ℝ) * p n (2 * j + 1) - r n 1 (parityPoint 1 n j)| ≤ ε)
    (hr : ∀ n, (r n 0 = parityDensity a 0 ∧ r n 1 = parityDensity a 1) ∨
      (r n 0 = parityDensity a 1 ∧ r n 1 = parityDensity a 0)) :
    Tendsto (fun n => paritySampleMass p 0 n l u + paritySampleMass p 1 n l u)
      atTop (𝓝 (∫ s in l..u, bulkDensity a s)) := by
  -- The source labels the branches by `(n-k) % 2`. Odd `n` interchanges them.
  let same : Set ℕ := {n | r n 0 = parityDensity a 0 ∧ r n 1 = parityDensity a 1}
  have hsup : (atTop ⊓ 𝓟 same) ⊔ (atTop ⊓ 𝓟 sameᶜ) = (atTop : Filter ℕ) := by
    rw [← inf_sup_left, sup_principal, union_compl_self, principal_univ, inf_top_eq]
  have hContinuous (η : ℕ) := continuousOn_parityDensity a η hl hu
  have hIntegrable (η : ℕ) : IntervalIntegrable (parityDensity a η) volume l u :=
    (hContinuous η).intervalIntegrable_of_Icc hlu
  have hAdd : ((∫ s in l..u, parityDensity a 0 s) / 2 +
      (∫ s in l..u, parityDensity a 1 s) / 2) = ∫ s in l..u, bulkDensity a s := by
    rw [← integral_parityDensity_mean a hl.le hlu hu.le, intervalIntegral.integral_div,
      intervalIntegral.integral_add (hIntegrable 0) (hIntegrable 1), add_div]
  rw [← hsup, tendsto_sup]
  constructor
  · have h₀ := tendsto_parity_sampleMass p 0 (L := atTop ⊓ 𝓟 same) inf_le_left hl hlu (hContinuous 0) (by
      intro ε hε
      apply eventually_inf_principal.2
      filter_upwards [h0 ε hε] with n hn hsame j hj
      change r n 0 = parityDensity a 0 ∧ r n 1 = parityDensity a 1 at hsame
      simpa only [hsame.1, Nat.add_zero] using hn j hj)
    have h₁ := tendsto_parity_sampleMass p 1 (L := atTop ⊓ 𝓟 same) inf_le_left hl hlu (hContinuous 1) (by
      intro ε hε
      apply eventually_inf_principal.2
      filter_upwards [h1 ε hε] with n hn hsame j hj
      change r n 0 = parityDensity a 0 ∧ r n 1 = parityDensity a 1 at hsame
      simpa only [hsame.2] using hn j hj)
    rw [← hAdd]
    exact h₀.add h₁
  · have hSwap (n : ℕ) (h : n ∈ sameᶜ) := (hr n).resolve_left h
    have h₀ := tendsto_parity_sampleMass p 0 (L := atTop ⊓ 𝓟 sameᶜ) inf_le_left hl hlu (hContinuous 1) (by
      intro ε hε
      apply eventually_inf_principal.2
      filter_upwards [h0 ε hε] with n hn hsame j hj
      simpa only [(hSwap n hsame).1, Nat.add_zero] using hn j hj)
    have h₁ := tendsto_parity_sampleMass p 1 (L := atTop ⊓ 𝓟 sameᶜ) inf_le_left hl hlu (hContinuous 0) (by
      intro ε hε
      apply eventually_inf_principal.2
      filter_upwards [h1 ε hε] with n hn hsame j hj
      simpa only [(hSwap n hsame).2] using hn j hj)
    rw [← hAdd, add_comm]
    exact h₀.add h₁

end ReflectionEntropy
