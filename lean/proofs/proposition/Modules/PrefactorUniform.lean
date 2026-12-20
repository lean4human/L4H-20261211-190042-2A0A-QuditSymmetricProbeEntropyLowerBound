import CoefficientPrefactor
import Mathlib.Topology.UniformSpace.HeineCantor

open Filter Set Finset
open scoped BigOperators Topology

namespace ReflectionEntropy

@[simp] theorem shiftedProduct_zero (x : ℝ) (r : ℕ) : shiftedProduct x 0 r = x^r := by
  simp [shiftedProduct]

theorem continuous_shiftedProduct (r : ℕ) :
    Continuous (fun p : ℝ × ℝ => shiftedProduct p.1 p.2 r) := by
  unfold shiftedProduct
  exact continuous_finsetProd _ fun j _ => continuous_fst.add (continuous_const.mul continuous_snd)

theorem continuousOn_candidatePrefactor (a η : ℕ) {l u : ℝ} (hl : 0 < l) :
    ContinuousOn (fun p : ℝ × ℝ => candidatePrefactor a η p.1 p.2)
      (Icc l u ×ˢ Icc (0 : ℝ) (1 / ((η : ℝ)+1))) := by
  have hc := continuous_shiftedProduct
  have hS := hc a
  have hD := (hc (a+1)).comp (continuous_const.prodMk continuous_snd :
    Continuous (fun p : ℝ × ℝ => ((1 : ℝ), p.2)))
  have hA := (hc η).comp (((continuous_const.sub continuous_fst).sub
    (continuous_const.mul continuous_snd)).prodMk continuous_snd :
    Continuous (fun p : ℝ × ℝ => (1-p.1-(η : ℝ)*p.2,p.2)))
  have hB := (hc (η+a+1)).comp (((continuous_const.add continuous_fst).sub
    (continuous_const.mul continuous_snd)).prodMk continuous_snd :
    Continuous (fun p : ℝ × ℝ => (1+p.1-(η : ℝ)*p.2,p.2)))
  have h₀ : Continuous fun p : ℝ × ℝ =>
      (2*p.1+((a : ℝ)+1)*p.2)*((a : ℝ)+1)*(shiftedProduct p.1 p.2 a)^2 := by
    exact (((continuous_const.mul continuous_fst).add
      (continuous_const.mul continuous_snd)).mul continuous_const).mul (hS.pow 2)
  unfold candidatePrefactor
  refine (h₀.continuousOn.div hD.continuousOn ?_).mul (hA.continuousOn.div hB.continuousOn ?_)
  · intro p hp
    exact (shiftedProduct_pos _ _ _ zero_lt_one hp.2.1).ne'
  · intro p hp
    apply (shiftedProduct_pos _ _ _ ?_ hp.2.1).ne'
    have hη : 0 ≤ (η : ℝ) := Nat.cast_nonneg _
    have hM : p.2 * ((η : ℝ)+1) ≤ 1 :=
      (le_div_iff₀ (by positivity : 0 < (η : ℝ)+1)).1 hp.2.2
    nlinarith [hp.1.1, hp.2.1]

/-- Uniform limit of the products of finitely many factorial shifts after normalization. -/
theorem candidatePrefactor_uniform (a η : ℕ) {l u : ℝ} (hl : 0 < l) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ s ∈ Icc l u,
      |candidatePrefactor a η s (1/(n : ℝ)) - candidatePrefactor a η s 0| ≤ ε := by
  intro ε hε
  let R := Icc l u ×ˢ Icc (0 : ℝ) (1/((η : ℝ)+1))
  have hR : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hC := hR.uniformContinuousOn_of_continuous (continuousOn_candidatePrefactor a η (u := u) hl)
  obtain ⟨δ, hδ, hδC⟩ := Metric.uniformContinuousOn_iff.1 hC ε hε
  have h := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have hmax : 0 < (1 : ℝ)/((η : ℝ)+1) := by positivity
  filter_upwards [h.eventually (Iio_mem_nhds (lt_min hδ hmax))] with n hn s hs
  have ht : 0 ≤ (1 : ℝ)/n := by positivity
  have h₁ : (s, (1 : ℝ)/n) ∈ R := ⟨hs, ht, (lt_min_iff.1 hn).2.le⟩
  have h₀ : (s, (0 : ℝ)) ∈ R := ⟨hs, le_rfl, hmax.le⟩
  have hdist : dist (s,(1 : ℝ)/n) (s,0) < δ := by
    simpa only [dist_prod_same_left, Real.dist_eq, sub_zero, abs_of_nonneg ht] using (lt_min_iff.1 hn).1
  simpa only [Real.dist_eq] using (hδC _ h₁ _ h₀ hdist).le

private theorem normalizedPrefactor_eq (a η : ℕ) {s : ℝ} (hs : 0 < s) (hu : s < 1) :
    candidatePrefactor a η s 0 * Real.sqrt ((1+s)/(1-s)) =
      2 * (a+1 : ℝ) * s^(2*a+1) * (1-s)^((η : ℝ)-1/2) /
        (1+s)^((η : ℝ)+(a : ℝ)+1/2) := by
  have h₁ : 0 < 1-s := sub_pos.2 hu
  have h₂ : 0 < 1+s := by linarith
  have hSq : Real.sqrt (1+s)^2 = 1+s := Real.sq_sqrt h₂.le
  simp only [candidatePrefactor, mul_zero, add_zero, sub_zero, shiftedProduct_zero, one_pow, div_one]
  rw [Real.rpow_sub h₁, Real.rpow_add h₂, Real.rpow_add h₂, Real.sqrt_div h₂.le,
    pow_succ s, pow_mul s 2 a, pow_succ (1+s) (η+a), pow_add (1+s)]
  simp only [Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  field_simp [h₁.ne', h₂.ne', (Real.sqrt_pos.2 h₁).ne', (Real.sqrt_pos.2 h₂).ne']
  rw [hSq]
  ring

theorem candidateLimit_eq_parityDensity (a η : ℕ) {s : ℝ} (hs : 0 < s) (hu : s < 1) :
    candidatePrefactor a η s 0 * Real.sqrt ((1+s)/(1-s)) *
        (if η = 0 then parityEven a (parityRatio s) else parityOdd a (parityRatio s))^2 =
      parityDensity a η s := by
  rw [normalizedPrefactor_eq a η hs hu]
  rfl

end ReflectionEntropy
