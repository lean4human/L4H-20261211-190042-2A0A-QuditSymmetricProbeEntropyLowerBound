import Mathlib

def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 3 ≤ d →
    ∀ δ : ℝ, 0 < δ →
      ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        let Word := Fin n → Fin d
        let Index := Word × Word
        let Coordinates := Fin d × Fin 2 → ℝ
        let dimension := Nat.choose (n + d - 1) (d - 1)
        let coordinate (x : Coordinates) (i : Fin d) : ℂ :=
          Complex.mk (x (i, 0)) (x (i, 1))
        let radiusSquared (x : Coordinates) : ℝ :=
          Finset.univ.sum fun i : Fin d => x (i, 0) ^ 2 + x (i, 1) ^ 2
        let restrictedVolume : MeasureTheory.Measure Coordinates :=
          MeasureTheory.Measure.restrict MeasureTheory.volume {x | radiusSquared x < 1}
        let ballVolume : ℝ := (restrictedVolume Set.univ).toReal
        let reflection (x : Coordinates) (i j : Fin d) : ℂ :=
          (if i = j then 1 else 0) -
            2 * coordinate x i * star (coordinate x j) / (radiusSquared x : ℂ)
        let probeNormalization : ℂ :=
          (Nat.factorial n : ℂ) * (Real.sqrt (dimension : ℝ) : ℂ)
        let amplitude (x : Coordinates) (u : Index) : ℂ :=
          (Finset.univ.sum fun σ : Equiv.Perm (Fin n) =>
            Finset.univ.prod fun t : Fin n =>
              reflection x (u.1 t) (u.2 (σ t))) / probeNormalization
        let density : Matrix Index Index ℂ := fun u v =>
          MeasureTheory.integral restrictedVolume
            (fun x => amplitude x u * star (amplitude x v)) / (ballVolume : ℂ)
        letI : DecidableEq Index := Classical.decEq Index
        ∃ eigenvalue : Index → ℝ,
          (∀ i, 0 ≤ eigenvalue i) ∧
          Matrix.charpoly density =
            (Finset.univ.prod fun i : Index => Polynomial.X - Polynomial.C (eigenvalue i : ℂ)) ∧
          2 * (1 - δ) * (Real.log (dimension : ℝ) / Real.log 2) ≤
            -(Finset.univ.sum fun i : Index =>
              eigenvalue i * (Real.log (eigenvalue i) / Real.log 2))
