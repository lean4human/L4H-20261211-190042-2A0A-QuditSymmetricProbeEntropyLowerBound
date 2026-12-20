import ParityBulk

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace ReflectionEntropy

noncomputable def spectrumBulk (p : ℕ → ℕ → ℝ) (n : ℕ) (l u : ℝ) : ℝ := by
  classical
  exact ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => (k : ℝ) / n ∈ Icc l u), p n k

private theorem parityPoint_eq (η n j : ℕ) :
    parityPoint η n j = ((2 * j + η : ℕ) : ℝ) / n := by
  simp [parityPoint, Nat.cast_add, Nat.cast_mul]

private theorem paritySampleMass_eq_filter (p : ℕ → ℕ → ℝ) (η : ℕ) (hη : η < 2)
    {n : ℕ} (hn : 0 < n) {l u : ℝ} (hlu : l ≤ u) (hu : u ≤ 1) (hmin : (η : ℝ) ≤ n * l) :
    paritySampleMass p η n l u = by
      classical
      exact ∑ k ∈ ((Finset.range (n + 1)).filter (fun k : ℕ => (k : ℝ) / n ∈ Icc l u)).filter
        (fun k => k % 2 = η), p n k := by
  classical
  unfold paritySampleMass
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  refine Finset.sum_bij (fun j _ => 2 * j + η) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    have hs := (mem_parityGrid_iff η n j hn hlu hmin).1 hj
    rw [parityPoint_eq] at hs
    have hupper : ((2 * j + η : ℕ) : ℝ) ≤ n := by
      have hup := (div_le_iff₀ hn').1 (hs.2.trans hu)
      simpa using hup
    have hkn : 2 * j + η ≤ n := by exact_mod_cast hupper
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨Nat.lt_succ_of_le hkn, hs⟩, by omega⟩
  · intro j _ k _ h
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨⟨_, hk⟩, hmod⟩ := hk
    have hrepr : 2 * (k / 2) + η = k := by omega
    refine ⟨k / 2, (mem_parityGrid_iff η n (k / 2) hn hlu hmin).2 ?_, hrepr⟩
    simpa only [parityPoint_eq, hrepr] using hk

theorem spectrumBulk_eq_parity (p : ℕ → ℕ → ℝ) {n : ℕ} (hn : 0 < n) {l u : ℝ}
    (hlu : l ≤ u) (hu : u ≤ 1) (hmin : (1 : ℝ) ≤ n * l) :
    spectrumBulk p n l u = paritySampleMass p 0 n l u + paritySampleMass p 1 n l u := by
  classical
  rw [paritySampleMass_eq_filter p 0 (by decide) hn hlu hu (by simpa using zero_le_one.trans hmin),
    paritySampleMass_eq_filter p 1 (by decide) hn hlu hu (by simpa using hmin)]
  unfold spectrumBulk
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun k : ℕ => k % 2 = 0)]
  congr 1
  congr 1
  ext k
  simp only [Finset.mem_filter]
  exact and_congr_right (fun _ => by omega)

/-- The finite sum over the source degrees whose normalized degree is in `[l,u]` has the
limit of the normalized limiting density. Source parity is the parity of `n-k`. -/
theorem tendsto_spectrumBulk (p : ℕ → ℕ → ℝ) (a : ℕ) {l u : ℝ}
    (hl : 0 < l) (hlu : l ≤ u) (hu : u < 1)
    (hApprox : ∀ E > 0, ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, (k : ℝ) / n ∈ Icc l u →
      |(n : ℝ) * p n k - parityDensity a ((n - k) % 2) ((k : ℝ) / n)| ≤ E) :
    Tendsto (fun n => spectrumBulk p n l u) atTop (𝓝 (∫ s in l..u, bulkDensity a s)) := by
  let r := fun (n η : ℕ) => parityDensity a ((n + η) % 2)
  have hr (n : ℕ) : (r n 0 = parityDensity a 0 ∧ r n 1 = parityDensity a 1) ∨
      (r n 0 = parityDensity a 1 ∧ r n 1 = parityDensity a 0) := by
    by_cases h : n % 2 = 0
    · left
      exact ⟨congrArg (parityDensity a) (by omega), congrArg (parityDensity a) (by omega)⟩
    · right
      exact ⟨congrArg (parityDensity a) (by omega), congrArg (parityDensity a) (by omega)⟩
  have h (η : ℕ) : ∀ E > 0, ∀ᶠ n : ℕ in atTop, ∀ j, parityPoint η n j ∈ Icc l u →
      |(n : ℝ) * p n (2*j+η) - r n η (parityPoint η n j)| ≤ E := by
    intro E hE
    filter_upwards [hApprox E hE, eventually_ge_atTop (1 : ℕ)] with n hnA hn j hj
    have hs : ((2 * j + η : ℕ) : ℝ) / n ∈ Icc l u := by simpa only [parityPoint_eq] using hj
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hupper : ((2 * j + η : ℕ) : ℝ) ≤ n := by
      have hup := (div_le_iff₀ hn').1 (hs.2.trans hu.le)
      simpa using hup
    have hkn : 2 * j + η ≤ n := by exact_mod_cast hupper
    have hpar : (n - (2 * j + η)) % 2 = (n + η) % 2 := by omega
    simpa only [r, hpar, parityPoint_eq] using hnA _ hkn hs
  refine Filter.Tendsto.congr' ?_ (tendsto_parity_average p a hl hlu hu r
    (by simpa only [Nat.add_zero] using h 0) (h 1) hr)
  filter_upwards [parity_point_eventually 1 hl] with n hn
  exact (spectrumBulk_eq_parity p hn.1 hlu hu.le (by simpa only [Nat.cast_one] using hn.2)).symm

/-- The compact interval can be chosen inside `(0,1)` with mass eventually above `1-ε`. -/
theorem eventually_spectrumBulk_ge (p : ℕ → ℕ → ℝ) (a : ℕ)
    (hApprox : ∀ {l u : ℝ}, 0 < l → l ≤ u → u < 1 → ∀ E > 0,
      ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, (k : ℝ) / n ∈ Icc l u →
      |(n : ℝ) * p n k - parityDensity a ((n - k) % 2) ((k : ℝ) / n)| ≤ E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ l u : ℝ, 0 < l ∧ l ≤ u ∧ u < 1 ∧ ∀ᶠ n : ℕ in atTop, 1 - ε ≤ spectrumBulk p n l u := by
  have hLim := tendsto_integral_bulkDensity_trim a
  have hNear : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < t ∧ t < 1 / 2 ∧ 1 - ε < ∫ s in t..(1 - t), bulkDensity a s := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      hLim.eventually (Ioi_mem_nhds (show 1 - ε < (1 : ℝ) by linarith))] with t hp ht hi
    exact ⟨hp, ht, hi⟩
  obtain ⟨t, hp, ht, hi⟩ := hNear.exists
  have hlu : t ≤ 1 - t := by linarith
  have hu : 1 - t < 1 := by linarith
  refine ⟨t, 1 - t, hp, hlu, hu, ?_⟩
  exact (tendsto_spectrumBulk p a hp hlu hu (hApprox hp hlu hu)).eventually
    (Ioi_mem_nhds hi) |>.mono (fun _ hn => le_of_lt hn)

end ReflectionEntropy
