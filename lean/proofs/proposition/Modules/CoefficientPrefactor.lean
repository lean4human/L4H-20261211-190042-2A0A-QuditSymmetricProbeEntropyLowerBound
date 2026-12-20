import CoefficientCentralUniform

open Finset
open scoped BigOperators

namespace ReflectionEntropy

noncomputable def shiftedProduct (x t : ℝ) (r : ℕ) : ℝ :=
  ∏ j ∈ range r, (x + ((j : ℝ) + 1) * t)

noncomputable def candidateNorm (a n k : ℕ) : ℝ :=
  (a.factorial : ℝ) * (n+k+a+1).factorial /
    (((a+k).factorial : ℝ)^2 * (2*(k : ℝ)+a+1) * (n-k).factorial)

noncomputable def candidateDimension (a n : ℕ) : ℝ := ((n+a+1).choose (a+1) : ℝ)

noncomputable def candidateWeight (a n k : ℕ) : ℝ :=
  (4 : ℝ)^k * finiteCoefficient a k ((n-k)/2) ((n-k)%2)^2 /
    (candidateDimension a n * candidateNorm a n k)

noncomputable def candidatePrefactor (a η : ℕ) (s t : ℝ) : ℝ :=
  (2*s+((a : ℝ)+1)*t) * ((a : ℝ)+1) * (shiftedProduct s t a)^2 /
    shiftedProduct 1 t (a+1) *
    (shiftedProduct (1-s-(η : ℝ)*t) t η /
      shiftedProduct (1+s-(η : ℝ)*t) t (η+a+1))

theorem factorial_shift (x r : ℕ) :
    ((x+r).factorial : ℝ) = (x.factorial : ℝ) * shiftedProduct x 1 r := by
  induction r with
  | zero => simp [shiftedProduct]
  | succ r ih =>
    rw [show x+(r+1)=x+r+1 by omega, Nat.factorial_succ, Nat.cast_mul, ih]
    unfold shiftedProduct
    rw [prod_range_succ]
    push_cast
    ring

theorem shiftedProduct_rescale (n : ℕ) (x : ℝ) (r : ℕ) :
    shiftedProduct (x/n) (1/(n : ℝ)) r = shiftedProduct x 1 r / (n : ℝ)^r := by
  unfold shiftedProduct
  rw [show (n : ℝ)^r = ∏ _j ∈ range r, (n : ℝ) by simp, ← prod_div_distrib]
  apply prod_congr rfl
  intro j _
  ring

theorem shiftedProduct_pos (x t : ℝ) (r : ℕ) (hx : 0 < x) (ht : 0 ≤ t) :
    0 < shiftedProduct x t r := by
  exact prod_pos fun j _ => add_pos_of_pos_of_nonneg hx (by positivity)

private theorem candidateDimension_factorial (a n : ℕ) :
    candidateDimension a n = ((n+a+1).factorial : ℝ) /
      (((a+1).factorial : ℝ) * n.factorial) := by
  unfold candidateDimension
  rw [Nat.cast_choose ℝ (by omega), show n+a+1-(a+1)=n by omega]

private theorem candidateGroup_nat {a n k m η : ℕ} (h : n = k+2*m+η) :
    (4 : ℝ)^k * ((k+m).choose k : ℝ)^2 /
        (candidateDimension a n * candidateNorm a n k) =
      (2*(k : ℝ)+a+1) * (a+1 : ℝ) * (shiftedProduct k 1 a)^2 /
          shiftedProduct n 1 (a+1) *
        (shiftedProduct (2*m : ℕ) 1 η / shiftedProduct (2*(k+m) : ℕ) 1 (η+a+1)) *
        ((4 : ℝ)^k * (m.centralBinom : ℝ) / ((k+m).centralBinom : ℝ)) := by
  rw [candidateDimension_factorial, candidateNorm, Nat.cast_choose ℝ (by omega : k ≤ k+m),
    show k+m-k=m by omega, Nat.centralBinom_eq_two_mul_choose m,
    Nat.centralBinom_eq_two_mul_choose (k+m),
    Nat.cast_choose ℝ (by omega : m ≤ 2*m), Nat.cast_choose ℝ (by omega : k+m ≤ 2*(k+m)),
    show 2*m-m=m by omega, show 2*(k+m)-(k+m)=k+m by omega,
    show n-k=2*m+η by omega, show n+k+a+1=2*(k+m)+(η+a+1) by omega,
    show n+a+1=n+(a+1) by omega, Nat.add_comm a k, factorial_shift k a,
    factorial_shift n (a+1), factorial_shift (2*m) η, factorial_shift (2*(k+m)) (η+a+1),
    Nat.factorial_succ a]
  have hf (j : ℕ) : (j.factorial : ℝ) ≠ 0 := by positivity
  have hD : shiftedProduct n 1 (a+1) ≠ 0 := by
    apply ne_of_gt
    exact prod_pos fun _ _ => by positivity
  have hP : shiftedProduct (2*(k+m) : ℕ) 1 (η+a+1) ≠ 0 := by
    apply ne_of_gt
    exact prod_pos fun _ _ => by positivity
  have hK : (2*(k : ℝ)+a+1) ≠ 0 := by positivity
  push_cast
  field_simp [hf, hD, hP, hK]

private theorem candidatePrefactor_rescale {a n k m η : ℕ} (hn : 0 < n)
    (h : n = k+2*m+η) :
    candidatePrefactor a η ((k : ℝ)/n) (1/n) =
      (n : ℝ) * ((2*(k : ℝ)+a+1) * (a+1 : ℝ) * (shiftedProduct k 1 a)^2 /
          shiftedProduct n 1 (a+1) *
        (shiftedProduct (2*m : ℕ) 1 η / shiftedProduct (2*(k+m) : ℕ) 1 (η+a+1))) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h' : (n : ℝ) = k+2*m+η := by exact_mod_cast h
  have h₁ : 1-(k : ℝ)/n-(η : ℝ)*(1/n) = ((2*m : ℕ) : ℝ)/n := by
    push_cast
    field_simp [hn']
    linarith
  have h₂ : 1+(k : ℝ)/n-(η : ℝ)*(1/n) = ((2*(k+m) : ℕ) : ℝ)/n := by
    push_cast
    field_simp [hn']
    linarith
  have h₃ : 2*((k : ℝ)/n)+((a : ℝ)+1)*(1/n) = (2*(k : ℝ)+a+1)/n := by ring
  have hD : shiftedProduct n 1 (a+1) ≠ 0 :=
    (shiftedProduct_pos _ _ _ (by positivity : 0 < (n : ℝ)) zero_le_one).ne'
  have hP : shiftedProduct (2*(k+m) : ℕ) 1 (η+a+1) ≠ 0 := by
    apply ne_of_gt
    exact prod_pos fun _ _ => by positivity
  have hdim : shiftedProduct 1 (1/(n : ℝ)) (a+1) =
      shiftedProduct n 1 (a+1) / (n : ℝ)^(a+1) := by
    simpa only [div_self hn'] using shiftedProduct_rescale n (n : ℝ) (a+1)
  unfold candidatePrefactor
  rw [h₁, h₂, h₃, hdim, shiftedProduct_rescale, shiftedProduct_rescale, shiftedProduct_rescale,
    pow_succ (n : ℝ) a, pow_succ (n : ℝ) (η+a), pow_add]
  field_simp [hn', hD, hP]

/-- Exact regrouping of the dimension and norm factors used in the compact limit. -/
theorem candidateWeight_regroup {a n k m η : ℕ} (hn : 0 < n)
    (h : n = k+2*m+η) (hη : η < 2) :
    (n : ℝ) * candidateWeight a n k =
      candidatePrefactor a η ((k : ℝ)/n) (1/n) *
        ((4 : ℝ)^k * (m.centralBinom : ℝ) / ((k+m).centralBinom : ℝ)) *
        (finiteCoefficient a k m η / ((k+m).choose k : ℝ))^2 := by
  have hm : (n-k)/2=m := by omega
  have hE : (n-k)%2=η := by omega
  have hchoose : ((k+m).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right k m)).ne'
  unfold candidateWeight
  rw [hm, hE, candidatePrefactor_rescale hn h, mul_assoc (n : ℝ), ← candidateGroup_nat h]
  field_simp [hchoose]

end ReflectionEntropy
