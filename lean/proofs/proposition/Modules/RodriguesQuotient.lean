import RodriguesDegree

open Polynomial

namespace ReflectionEntropy

theorem rodriguesDifference_degree_le (a n k : ℕ) :
    ((polynomialBackward^[k]) (rodriguesRaw a n k)).natDegree ≤ a+k := by
  have h := polynomialBackward_iter_degree_le (rodriguesRaw a n k) k
  rw [rodriguesRaw_degree] at h
  exact h.trans (by omega)

theorem rodriguesDifference_coeff (a n k : ℕ) :
    (((polynomialBackward^[k]) (rodriguesRaw a n k)).coeff (a+k)) =
      (-1:ℝ)^(a+k) * ((a+2*k).factorial : ℝ) /
        ((k.factorial : ℝ) * ((a+k).factorial : ℝ)^2) := by
  have h := polynomialBackward_iter_top (rodriguesRaw a n k) k
    (by rw [rodriguesRaw_degree]; omega)
  rw [rodriguesRaw_degree, show a + 2*k - k = a+k by omega, rodriguesRaw_lead] at h
  have hfact (j : ℕ) : (j.factorial : ℝ) ≠ 0 := by positivity
  apply (eq_div_iff (mul_ne_zero (hfact _) (pow_ne_zero _ (hfact _)))).mpr
  calc
    _ = (((polynomialBackward^[k]) (rodriguesRaw a n k)).coeff (a+k) *
        ((a+k).factorial : ℝ)) * ((k.factorial:ℝ)*((a+k).factorial:ℝ)) := by ring
    _ = _ := by rw [h]; field_simp

theorem rodriguesDifference_degree (a n k : ℕ) :
    ((polynomialBackward^[k]) (rodriguesRaw a n k)).natDegree = a+k := by
  apply le_antisymm (rodriguesDifference_degree_le a n k)
  by_contra! hlt
  have hz := Polynomial.coeff_eq_zero_of_natDegree_lt hlt
  rw [rodriguesDifference_coeff] at hz
  exact (div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0))
    (by positivity)) (by positivity)) hz

theorem rodrigues_quotient (a n k : ℕ) :
    ∃ p : ℝ[X],
      (polynomialBackward^[k]) (rodriguesRaw a n k) = rodriguesDivisor a n * p ∧
      p.natDegree=k ∧ p.leadingCoeff =
        (-1:ℝ)^(a+k) * ((a+2*k).factorial : ℝ) /
          ((k.factorial : ℝ) * ((a+k).factorial : ℝ)^2) := by
  obtain ⟨p,hp⟩ : rodriguesDivisor a n ∣
      (polynomialBackward^[k]) (rodriguesRaw a n k) := rodrigues_weight_dvd a n k
  have hpne : p ≠ 0 := by
    intro h
    have hz := rodriguesDifference_coeff a n k
    rw [hp,h,mul_zero,coeff_zero] at hz
    exact (div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0))
      (by positivity)) (by positivity)) hz.symm
  have hdeg := rodriguesDifference_degree a n k
  rw [hp, natDegree_mul (rodriguesDivisor_monic a n).ne_zero hpne,
    rodriguesDivisor_degree] at hdeg
  refine ⟨p,hp,by omega,?_⟩
  have hlead := rodriguesDifference_coeff a n k
  rw [← rodriguesDifference_degree a n k, coeff_natDegree, hp, leadingCoeff_mul,
    (rodriguesDivisor_monic a n).leadingCoeff, one_mul] at hlead
  have hpdeg : (rodriguesDivisor a n * p).natDegree = a+k := by
    rw [← hp, rodriguesDifference_degree]
  rwa [hpdeg] at hlead


end ReflectionEntropy
