import OccupationReflection

open Matrix

namespace ReflectionEntropy

private noncomputable def avoidsEquiv {d k : ℕ} (i : Fin d) :
    Sym {j : Fin d // j ≠ i} k ≃ {s : Sym (Fin d) k // i ∉ s} := by
  classical
  refine Equiv.ofBijective (fun s => ⟨s.map Subtype.val, ?_⟩) ⟨?_, ?_⟩
  · intro hi
    change i ∈ Multiset.map Subtype.val (s : Multiset {j : Fin d // j ≠ i}) at hi
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hi
    exact j.property hj
  · intro a b h
    exact Sym.map_injective Subtype.val_injective _ (congrArg Subtype.val h)
  · rintro ⟨s, hs⟩
    refine ⟨s.attach.map (fun j => ⟨j.val, fun h => hs (h ▸ j.property)⟩), ?_⟩
    apply Subtype.ext
    change (s.attach.map _).map Subtype.val = s
    rw [Sym.map_map]
    exact s.attach_map_coe

noncomputable def fixedOccupationEquiv {d n : ℕ} (i : Fin d) (r : Fin (n+1)) :
    {s : Sym (Fin d) n // (s : Multiset (Fin d)).count i = r.val} ≃
      Sym {j : Fin d // j ≠ i} (n-r.val) := by
  classical
  let fill : Sym {j : Fin d // j ≠ i} (n-r.val) →
      {s : Sym (Fin d) n // (s : Multiset (Fin d)).count i = r.val} :=
    fun s => ⟨((avoidsEquiv i) s).val.fill i r,
      Sym.count_coe_fill_self_of_notMem ((avoidsEquiv i) s).property⟩
  refine (Equiv.ofBijective fill ⟨?_, ?_⟩).symm
  · intro a b h
    have ha : (((avoidsEquiv i) a).val.fill i r).filterNe i =
        ⟨r, ((avoidsEquiv i) a).val⟩ :=
      Sym.filter_ne_fill i ⟨r, ((avoidsEquiv i) a).val⟩ ((avoidsEquiv i) a).property
    have hb : (((avoidsEquiv i) b).val.fill i r).filterNe i =
        ⟨r, ((avoidsEquiv i) b).val⟩ :=
      Sym.filter_ne_fill i ⟨r, ((avoidsEquiv i) b).val⟩ ((avoidsEquiv i) b).property
    have he := congrArg (fun t => (Sym.filterNe i t.1).2.val) h
    rw [show (fill a).val = ((avoidsEquiv i) a).val.fill i r by rfl,
      show (fill b).val = ((avoidsEquiv i) b).val.fill i r by rfl, ha, hb] at he
    exact (avoidsEquiv i).injective (Subtype.ext (Subtype.ext he))
  · rintro ⟨s, hs⟩
    have hr : (s.filterNe i).1 = r := Fin.ext hs
    have ha : i ∉ (s.filterNe i).2 := by
      intro hi
      change i ∈ (s : Multiset (Fin d)).filter (i ≠ ·) at hi
      exact (Multiset.mem_filter.mp hi).2 rfl
    have hfil := Sym.fill_filterNe i s
    generalize hpair : s.filterNe i = p at *
    rcases p with ⟨r', u⟩
    dsimp only at hr ha hfil
    subst r'
    refine ⟨(avoidsEquiv i).symm ⟨u,ha⟩, Subtype.ext ?_⟩
    change ((avoidsEquiv i) ((avoidsEquiv i).symm ⟨u,ha⟩)).val.fill i r = s
    rw [Equiv.apply_symm_apply, hfil]

theorem fixedOccupation_card {d n : ℕ} (hd : 2 ≤ d) (i : Fin d) (r : Fin (n+1)) :
    Fintype.card {s : Sym (Fin d) n // (s : Multiset (Fin d)).count i = r.val} =
      Nat.choose (n-r.val+d-2) (n-r.val) := by
  classical
  rw [Fintype.card_congr (fixedOccupationEquiv i r), Sym.card_sym_eq_choose,
    Fintype.card_subtype_compl, Fintype.card_fin]
  have hf : Fintype.card {j : Fin d // j=i} = 1 :=
    Fintype.card_unique
  rw [hf]
  congr 1
  omega


end ReflectionEntropy
