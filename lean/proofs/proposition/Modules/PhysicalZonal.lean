import PhysicalEquivariance
import ReflectionMasses
import BernsteinOccupation

open Matrix
open scoped BigOperators InnerProductSpace

namespace ReflectionEntropy

noncomputable def zonalVector {d n : ℕ} (i : Fin d) (f : ℕ → ℂ) :
    OccupationPair d n → ℂ :=
  fun s => if s.1 = s.2 then f ((s.1 : Multiset (Fin d)).count i) else 0

private theorem zonal_sum_by_count {d n : ℕ} (hd : 2 ≤ d) (i : Fin d)
    (f : ℕ → ℂ) :
    (∑ s : Sym (Fin d) n, f ((s : Multiset (Fin d)).count i)) =
      ∑ r ∈ Finset.range (n+1), ((n-r+(d-2)).choose (d-2) : ℂ) * f r := by
  classical
  let g : Sym (Fin d) n → Fin (n+1) := fun s => ⟨(s : Multiset (Fin d)).count i,
    Nat.lt_succ_of_le (by simpa using Multiset.count_le_card i (s : Multiset (Fin d)))⟩
  have hcard (r : Fin (n+1)) :
      Fintype.card {s : Sym (Fin d) n // g s = r} =
        (n-r.val+(d-2)).choose (d-2) := by
    let e : {s : Sym (Fin d) n // g s = r} ≃
        {s : Sym (Fin d) n // (s : Multiset (Fin d)).count i = r.val} :=
      Equiv.subtypeEquivRight fun s => Fin.ext_iff
    rw [Fintype.card_congr e, fixedOccupation_card hd]
    have h := Nat.choose_symm (n:=n-r.val+d-2) (k:=n-r.val) (by omega)
    rw [show n-r.val+d-2-(n-r.val)=d-2 by omega] at h
    rw [← h, Nat.add_sub_assoc hd]
  rw [← Fintype.sum_fiberwise g (fun s => f ((s : Multiset (Fin d)).count i))]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro r _
  have he (s : {s : Sym (Fin d) n // g s = r}) :
      f ((s.val : Multiset (Fin d)).count i) = f r.val :=
    congrArg f (congrArg Fin.val s.property)
  simp only [he, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul, Finset.card_univ, hcard]

theorem zonalVector_inner {d n : ℕ} (hd : 2 ≤ d) (i : Fin d) (f g : ℕ → ℂ) :
    ⟪WithLp.toLp 2 (zonalVector (n:=n) i f), WithLp.toLp 2 (zonalVector (n:=n) i g)⟫_ℂ =
      ∑ r ∈ Finset.range (n+1), ((n-r+(d-2)).choose (d-2) : ℂ) * star (f r) * g r := by
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, dotProduct]
  simp only [Fintype.sum_prod_type, Pi.star_apply, zonalVector]
  have hh (s : Sym (Fin d) n) :
      (∑ t : Sym (Fin d) n, star (if s = t then f ((s : Multiset (Fin d)).count i) else 0) *
        (if s = t then g ((s : Multiset (Fin d)).count i) else 0)) =
      star (f ((s : Multiset (Fin d)).count i)) * g ((s : Multiset (Fin d)).count i) := by
    simp only [apply_ite star, star_zero, zero_mul, ite_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  simp only [hh]
  rw [zonal_sum_by_count hd i (fun r => star (f r) * g r)]
  simp only [mul_assoc]


end ReflectionEntropy
