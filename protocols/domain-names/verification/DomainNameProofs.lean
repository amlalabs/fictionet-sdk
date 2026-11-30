module

public import FictionetProtoDomainNames
public import DomainNames.Facts.Part

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_proto_domain_names

namespace DomainNameProofs

set_option backward.isDefEq.respectTransparency false

theorem fold_case_spec (b : U8) :
    fictionet_proto_domain_names.fold_case b = ok (DomainNames.foldCase b) := by
  unfold fictionet_proto_domain_names.fold_case DomainNames.foldCase
  by_cases hlo : b < 65#u8
  · have hv : b.val < 65 := by scalar_tac
    simp [hlo, show ¬ (65 ≤ b.val ∧ b.val ≤ 90) by omega]
  · by_cases hhi : b > 90#u8
    · have hv : 90 < b.val := by scalar_tac
      simp [hlo, hhi, show ¬ (65 ≤ b.val ∧ b.val ≤ 90) by omega]
    · have hv : 65 ≤ b.val ∧ b.val ≤ 90 := by scalar_tac
      simp only [hlo, hhi, hv, and_self, ↓reduceIte]
      have hs := U8.add_spec (x := b) (y := 32#u8) (by scalar_tac)
      obtain ⟨v, he, hv⟩ : ∃ v, b + 32#u8 = ok v ∧ v.val = b.val + 32 := by
        cases h : b + 32#u8 <;> simp_all
      rw [he]
      congr 1
      apply UScalar.eq_of_val_eq
      rw [Wire.byte_val]
      have hb := Wire.val_lt b
      omega

theorem label_valid_spec (l : Slice U8) :
    fictionet_proto_domain_names.label_valid l = ok (DomainNames.labelValid l.val) := by
  simp only [fictionet_proto_domain_names.label_valid, core.slice.Slice.is_empty, Slice.len,
    bind_ok, DomainNames.labelValid]
  split <;> rename_i h
  · have hz : l.val.length = 0 := by scalar_tac
    simp [hz]
  · have hz : l.val.length ≠ 0 := by scalar_tac
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro hv
      exact ⟨by omega, by scalar_tac⟩
    · intro hv
      scalar_tac

theorem case_equal_loop_body_spec (a b : Slice U8) (i : Usize)
    (hlen : a.val.length = b.val.length) :
    fictionet_proto_domain_names.case_equal_loop.body a b i =
      if h : i.val < a.val.length then
        if DomainNames.foldCase a.val[i.val] = DomainNames.foldCase b.val[i.val] then
          do let j ← i + 1#usize; ok (cont j)
        else ok (done false)
      else ok (done true) := by
  unfold fictionet_proto_domain_names.case_equal_loop.body
  by_cases h : i.val < a.val.length
  · have hi : i < Slice.len a := by scalar_tac
    have hb : i.val < b.val.length := by omega
    have haidx : Slice.index_usize a i = ok a.val[i.val] := by
      have hs := Slice.index_usize_spec a i h
      cases hh : Slice.index_usize a i <;> simp_all
    have hbidx : Slice.index_usize b i = ok b.val[i.val] := by
      have hs := Slice.index_usize_spec b i hb
      cases hh : Slice.index_usize b i <;> simp_all
    simp only [hi, h, ↓reduceDIte, ↓reduceIte, haidx, hbidx, bind_ok, fold_case_spec]
    simp only [bne_iff_ne, ite_not]
  · have hi : ¬ i < Slice.len a := by scalar_tac
    simp [hi, h]

theorem case_equal_loop_spec (a b : Slice U8) (i : Usize)
    (hlen : a.val.length = b.val.length) (hi : i.val ≤ a.val.length) :
    fictionet_proto_domain_names.case_equal_loop a b i =
      ok (DomainNames.caseEqual (a.val.drop i.val) (b.val.drop i.val)) := by
  generalize hk : a.val.length - i.val = k
  induction k using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    rw [fictionet_proto_domain_names.case_equal_loop, loop, case_equal_loop_body_spec a b i hlen]
    by_cases h : i.val < a.val.length
    · simp only [h, ↓reduceDIte]
      have hb : i.val < b.val.length := by omega
      have haDrop : a.val.drop i.val = a.val[i.val] :: a.val.drop (i.val + 1) := by
        exact List.drop_eq_getElem_cons h
      have hbDrop : b.val.drop i.val = b.val[i.val] :: b.val.drop (i.val + 1) := by
        exact List.drop_eq_getElem_cons hb
      by_cases he : DomainNames.foldCase a.val[i.val] = DomainNames.foldCase b.val[i.val]
      · simp only [he, ↓reduceIte]
        obtain ⟨j, hj, hjv⟩ : ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
          have hs := Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)
          cases hh : i + 1#usize <;> simp_all
        simp only [hj, bind_ok]
        have ht := ih (a.val.length - j.val) (by omega) j (by omega) rfl
        rw [← fictionet_proto_domain_names.case_equal_loop, ht]
        rw [haDrop, hbDrop]
        simp only [DomainNames.caseEqual, DomainNames.canonical, List.map_cons,
          List.cons_beq_cons, he, beq_self_eq_true, Bool.true_and, hjv]
      · simp only [he, ↓reduceIte, bind_ok]
        rw [haDrop, hbDrop]
        simp only [DomainNames.caseEqual, DomainNames.canonical, List.map_cons,
          List.cons_beq_cons, beq_eq_false_iff_ne.mpr he, Bool.false_and]
    · have hz : i.val = a.val.length := by omega
      simp [DomainNames.caseEqual, DomainNames.canonical, hz, ← hlen]

theorem case_equal_spec (a b : Slice U8) :
    fictionet_proto_domain_names.case_equal a b = ok (DomainNames.caseEqual a.val b.val) := by
  unfold fictionet_proto_domain_names.case_equal
  by_cases hlen : a.val.length = b.val.length
  · have he : Slice.len a = Slice.len b := by scalar_tac
    simp only [he, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    simpa using case_equal_loop_spec a b 0#usize hlen (by simp)
  · have hn : DomainNames.canonical a.val ≠ DomainNames.canonical b.val := by
      intro h
      have := congrArg List.length h
      simp only [DomainNames.canonical, List.length_map] at this
      exact hlen this
    simp [hlen, DomainNames.caseEqual, hn]

/-- The labelSyntax, octetCase and byteComparison obligations, with only
structural slice projection and Result-to-Option conversion at the boundary. -/
theorem comparison_obligations :
    (∀ l : Slice U8, Option.ofResult (fictionet_proto_domain_names.label_valid l) =
      some (DomainNames.labelValid l.val)) ∧
    (∀ b : U8, Option.ofResult (fictionet_proto_domain_names.fold_case b) =
      some (DomainNames.foldCase b)) ∧
    (∀ a b : Slice U8, Option.ofResult (fictionet_proto_domain_names.case_equal a b) =
      some (DomainNames.caseEqual a.val b.val)) := by
  exact ⟨fun l => by rw [label_valid_spec]; rfl,
    fun b => by rw [fold_case_spec]; rfl,
    fun a b => by rw [case_equal_spec]; rfl⟩

#print axioms fold_case_spec
#print axioms label_valid_spec
#print axioms case_equal_spec
#print axioms comparison_obligations

local notation "labelInst" => fictionet_proto_domain_names.Label.Insts.Fictionet_proto_domain_namesLabelBytes

def nameView (ls : Slice fictionet_proto_domain_names.Label) : DomainNames.Name :=
  ls.val.map (fun l => l.octets.val)

theorem label_bytes_spec (l : fictionet_proto_domain_names.Label) :
    fictionet_proto_domain_names.Label.Insts.Fictionet_proto_domain_namesLabelBytes.bytes l = ok l.octets := by
  rfl

theorem name_valid_loop_body_spec (ls : Slice fictionet_proto_domain_names.Label) (i size : Usize)
    (hs : size.val ≤ 255) :
    fictionet_proto_domain_names.name_valid_loop.body labelInst ls i size =
      if i < Slice.len ls then do
        let l ← Slice.index_usize ls i
        if DomainNames.labelValid l.octets.val then
          if l.octets.val.length < 255 - size.val then
            do let n ← Slice.len l.octets + 1#usize
               let total ← size + n
               let j ← i + 1#usize
               ok (cont (j, total))
          else ok (done false)
        else ok (done false)
      else ok (done true) := by
  unfold fictionet_proto_domain_names.name_valid_loop.body
  by_cases hi : i < Slice.len ls
  · simp only [hi, ↓reduceIte]
    have h : i.val < ls.val.length := by scalar_tac
    have hx : Slice.index_usize ls i = ok ls.val[i.val] := by
      have hspec := Slice.index_usize_spec ls i h
      cases he : Slice.index_usize ls i <;> simp_all
    simp only [hx, bind_ok]
    generalize ls.val[i.val] = l
    simp only [label_bytes_spec, bind_ok, label_valid_spec]
    by_cases hv : DomainNames.labelValid l.octets.val = true
    · simp only [hv, ↓reduceIte]
      obtain ⟨remaining, hr, hrv⟩ : ∃ r, 255#usize - size = ok r ∧ r.val = 255 - size.val := by
        have hh := Usize.sub_spec (x := 255#usize) (y := size) (by scalar_tac)
        cases he : 255#usize - size <;> simp_all
      simp only [hr, bind_ok]
      by_cases hl : l.octets.val.length < 255 - size.val
      · have hn : ¬ Slice.len l.octets >= remaining := by scalar_tac
        simp only [hl, hn, ↓reduceIte]
      · have hn : Slice.len l.octets >= remaining := by scalar_tac
        simp only [hl, hn, ↓reduceIte]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
  · simp only [hi, ↓reduceIte]

theorem name_valid_loop_spec (ls : Slice fictionet_proto_domain_names.Label) (i size : Usize)
    (hi : i.val ≤ ls.val.length) (hs : size.val ≤ 255) :
    fictionet_proto_domain_names.name_valid_loop labelInst ls i size =
      ok (((nameView ls).drop i.val).all DomainNames.labelValid &&
        decide ((((nameView ls).drop i.val).map (fun l => l.length + 1)).sum + size.val ≤ 255)) := by
  generalize hk : ls.val.length - i.val = k
  induction k using Nat.strong_induction_on generalizing i size with
  | _ k ih =>
    rw [fictionet_proto_domain_names.name_valid_loop, loop]
    simp only []
    rw [name_valid_loop_body_spec ls i size hs]
    by_cases h : i.val < ls.val.length
    · have hi' : i < Slice.len ls := by scalar_tac
      have hx : Slice.index_usize ls i = ok ls.val[i.val] := by
        have hspec := Slice.index_usize_spec ls i h
        cases he : Slice.index_usize ls i <;> simp_all
      simp only [hi', ↓reduceIte, hx, bind_ok]
      have hd : (nameView ls).drop i.val = ls.val[i.val].octets.val ::
          (nameView ls).drop (i.val + 1) := by
        simp only [nameView]
        rw [← List.map_drop, List.drop_eq_getElem_cons h, List.map_cons, List.map_drop]
      rw [hd]
      by_cases hv : DomainNames.labelValid ls.val[i.val].octets.val = true
      · simp only [hv, ↓reduceIte, List.all_cons, Bool.true_and, List.map_cons, List.sum_cons]
        by_cases hl : ls.val[i.val].octets.val.length < 255 - size.val
        · simp only [hl, ↓reduceIte]
          obtain ⟨n, hn, hnv⟩ : ∃ n, Slice.len ls.val[i.val].octets + 1#usize = ok n ∧
              n.val = ls.val[i.val].octets.val.length + 1 := by
            have hh := Usize.add_spec (x := Slice.len ls.val[i.val].octets) (y := 1#usize) (by scalar_tac)
            cases he : Slice.len ls.val[i.val].octets + 1#usize <;> simp_all
          obtain ⟨total, ht, htv⟩ : ∃ total, size + n = ok total ∧ total.val = size.val + n.val := by
            have hh := Usize.add_spec (x := size) (y := n) (by scalar_tac)
            cases he : size + n <;> simp_all
          obtain ⟨j, hj, hjv⟩ : ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
            have hh := Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)
            cases he : i + 1#usize <;> simp_all
          simp only [hn, ht, hj, bind_ok]
          rw [← fictionet_proto_domain_names.name_valid_loop,
            ih (ls.val.length - j.val) (by omega) j total (by omega) (by omega) rfl]
          simp only [hjv, htv, hnv]
          simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        · have hn : ¬ (ls.val[i.val].octets.val.length + 1 +
              ((nameView ls).drop (i.val + 1) |>.map (fun l => l.length + 1)).sum) + size.val ≤ 255 := by omega
          simp only [hl, ↓reduceIte, bind_ok, decide_eq_false hn, Bool.and_false]
      · simp [hv, List.all_cons]
    · have hz : i.val = ls.val.length := by omega
      have hi' : ¬ i < Slice.len ls := by scalar_tac
      simp [hi', nameView, hz, hs]

theorem name_valid_spec (ls : Slice fictionet_proto_domain_names.Label) :
    fictionet_proto_domain_names.name_valid labelInst ls = ok (DomainNames.nameValid (nameView ls)) := by
  rw [fictionet_proto_domain_names.name_valid, name_valid_loop_spec ls 0#usize 1#usize (by simp) (by decide)]
  simp [DomainNames.nameValid, DomainNames.wireLength]

theorem same_name_loop_body_spec (a b : Slice fictionet_proto_domain_names.Label) (i : Usize)
    (hlen : a.val.length = b.val.length) :
    fictionet_proto_domain_names.same_name_loop.body labelInst a b i =
      if h : i.val < a.val.length then
        if DomainNames.caseEqual a.val[i.val].octets.val b.val[i.val].octets.val then
          do let j ← i + 1#usize; ok (cont j)
        else ok (done false)
      else ok (done true) := by
  unfold fictionet_proto_domain_names.same_name_loop.body
  by_cases h : i.val < a.val.length
  · have hi : i < Slice.len a := by scalar_tac
    have hb : i.val < b.val.length := by omega
    have haidx : Slice.index_usize a i = ok a.val[i.val] := by
      have hs := Slice.index_usize_spec a i h
      cases he : Slice.index_usize a i <;> simp_all
    have hbidx : Slice.index_usize b i = ok b.val[i.val] := by
      have hs := Slice.index_usize_spec b i hb
      cases he : Slice.index_usize b i <;> simp_all
    simp only [hi, h, ↓reduceDIte, ↓reduceIte, haidx, hbidx, bind_ok,
      label_bytes_spec, case_equal_spec]
  · have hi : ¬ i < Slice.len a := by scalar_tac
    simp [hi, h]

theorem same_name_loop_spec (a b : Slice fictionet_proto_domain_names.Label) (i : Usize)
    (hlen : a.val.length = b.val.length) (hi : i.val ≤ a.val.length) :
    fictionet_proto_domain_names.same_name_loop labelInst a b i =
      ok (DomainNames.sameName ((nameView a).drop i.val) ((nameView b).drop i.val)) := by
  generalize hk : a.val.length - i.val = k
  induction k using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    rw [fictionet_proto_domain_names.same_name_loop, loop, same_name_loop_body_spec a b i hlen]
    by_cases h : i.val < a.val.length
    · simp only [h, ↓reduceDIte]
      have hb : i.val < b.val.length := by omega
      have haDrop : (nameView a).drop i.val = a.val[i.val].octets.val :: (nameView a).drop (i.val + 1) := by
        simp only [nameView]
        rw [← List.map_drop, List.drop_eq_getElem_cons h, List.map_cons, List.map_drop]
      have hbDrop : (nameView b).drop i.val = b.val[i.val].octets.val :: (nameView b).drop (i.val + 1) := by
        simp only [nameView]
        rw [← List.map_drop, List.drop_eq_getElem_cons hb, List.map_cons, List.map_drop]
      by_cases he : DomainNames.caseEqual a.val[i.val].octets.val b.val[i.val].octets.val = true
      · simp only [he, ↓reduceIte]
        obtain ⟨j, hj, hjv⟩ : ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
          have hs := Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)
          cases hh : i + 1#usize <;> simp_all
        simp only [hj, bind_ok]
        rw [← fictionet_proto_domain_names.same_name_loop, ih (a.val.length - j.val) (by omega) j (by omega) rfl]
        rw [haDrop, hbDrop]
        simp only [DomainNames.caseEqual] at he
        simp only [DomainNames.sameName, List.map_cons, List.cons_beq_cons, hjv,
          he, Bool.true_and]
      · have hf : DomainNames.caseEqual a.val[i.val].octets.val b.val[i.val].octets.val = false := by
          exact Bool.eq_false_iff.mpr he
        simp only [hf, Bool.false_eq_true, ↓reduceIte, bind_ok]
        rw [haDrop, hbDrop]
        simp only [DomainNames.sameName, List.map_cons, List.cons_beq_cons,
          show (DomainNames.canonical a.val[i.val].octets.val ==
            DomainNames.canonical b.val[i.val].octets.val) = false by
              exact hf, Bool.false_and]
    · have hz : i.val = a.val.length := by omega
      simp [DomainNames.sameName, nameView, hz, ← hlen]

theorem same_name_spec (a b : Slice fictionet_proto_domain_names.Label) :
    fictionet_proto_domain_names.same_name labelInst a b = ok (DomainNames.sameName (nameView a) (nameView b)) := by
  unfold fictionet_proto_domain_names.same_name
  by_cases hlen : a.val.length = b.val.length
  · have he : Slice.len a = Slice.len b := by scalar_tac
    simp only [he, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    simpa using same_name_loop_spec a b 0#usize hlen (by simp)
  · have hn : (nameView a).map DomainNames.canonical ≠ (nameView b).map DomainNames.canonical := by
      intro h
      have := congrArg List.length h
      simp only [nameView, List.length_map] at this
      exact hlen this
    simp [hlen, DomainNames.sameName, hn]

#print axioms name_valid_spec
#print axioms same_name_spec

end DomainNameProofs
