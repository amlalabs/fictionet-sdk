module

public import FictionetProtoDomainNames
public import WirePrelude
import all FictionetProtoDomainNames.Groups.Label_Insts_Fictionet_proto_domain_namesLabelBytes_bytes
import all FictionetProtoDomainNames.Groups.case_equal_loop_body
import all FictionetProtoDomainNames.Groups.fold_case
import all FictionetProtoDomainNames.Groups.label_valid
import all FictionetProtoDomainNames.Groups.name_valid_loop_body
import all FictionetProtoDomainNames.Groups.same_name_loop_body

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_proto_domain_names

namespace DomainNamesProofs.Effect

set_option backward.isDefEq.respectTransparency false

local notation "labelInst" =>
  fictionet_proto_domain_names.Label.Insts.Fictionet_proto_domain_namesLabelBytes

/-! ## Slice and scalar helper lemmas -/

theorem range_index (s : Slice U8) (a b : Usize) (h1 : a.val ≤ b.val) (h2 : b.val ≤ s.val.length) :
    ∃ part, core.slice.index.SliceIndexRangeUsizeSlice.index { start := a, «end» := b } s = ok part ∧
      part.val = (s.val.drop a.val).take (b.val - a.val) := by
  have hs := core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    (α := U8) { start := a, «end» := b } s (by scalar_tac) (by scalar_tac)
  cases he : core.slice.index.SliceIndexRangeUsizeSlice.index { start := a, «end» := b } s <;>
    simp_all
  rfl

theorem to_index (s : Slice U8) (b : Usize) (h : b.val ≤ s.val.length) :
    ∃ part, core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := b } s = ok part ∧
      part.val = s.val.take b.val := by
  have hs := core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
    (α := U8) { «end» := b } s (by scalar_tac)
  cases he : core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := b } s <;> simp_all

theorem from_index (s : Slice U8) (a : Usize) (h : a.val ≤ s.val.length) :
    ∃ part, core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := a } s = ok part ∧
      part.val = s.val.drop a.val := by
  have hs := core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
    (α := U8) { start := a } s (by scalar_tac)
  cases he : core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := a } s <;> simp_all

theorem index_at (s : Slice U8) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val] := by
  have hs := Slice.index_usize_spec s i h
  cases he : Slice.index_usize s i <;> simp_all

theorem add_ok (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ c, a + b = ok c ∧ c.val = a.val + b.val := by
  have hs := Usize.add_spec (x := a) (y := b) h
  cases he : a + b <;> simp_all

theorem add_one (a : Usize) (h : a.val + 1 ≤ Usize.max) :
    ∃ c, a + 1#usize = ok c ∧ c.val = a.val + 1 := by
  have hs := Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac)
  cases he : a + 1#usize <;> simp_all

theorem sub_ok (a b : Usize) (h : b.val ≤ a.val) :
    ∃ c, a - b = ok c ∧ c.val = a.val - b.val := by
  have hs := Usize.sub_spec (x := a) (y := b) (by scalar_tac)
  cases he : a - b <;> simp_all

/-! ## Case folding, label validity, and name comparison -/

def foldByte (b : U8) : U8 :=
  if 65 ≤ b.val ∧ b.val ≤ 90 then Wire.byte (b.val + 32) else b

def labelOk (l : List U8) : Bool :=
  decide (1 ≤ l.length ∧ l.length ≤ 63)

def caseEq (a b : List U8) : Bool :=
  a.map foldByte == b.map foldByte

def labelList (ls : Slice fictionet_proto_domain_names.Label) : List (List U8) :=
  ls.val.map (fun l => l.octets.val)

def nameOk (ls : List (List U8)) : Bool :=
  ls.all labelOk && decide ((ls.map (fun l => l.length + 1)).sum + 1 ≤ 255)

def sameNameOk (a b : List (List U8)) : Bool :=
  a.map (List.map foldByte) == b.map (List.map foldByte)

theorem fold_case_effect (b : U8) :
    fictionet_proto_domain_names.fold_case b = ok (foldByte b) := by
  unfold fictionet_proto_domain_names.fold_case foldByte
  by_cases hlo : b < 65#u8
  · have hv : b.val < 65 := by scalar_tac
    simp [hlo, show ¬ (65 ≤ b.val ∧ b.val ≤ 90) by omega]
  · by_cases hhi : b > 90#u8
    · have hv : 90 < b.val := by scalar_tac
      simp [hlo, hhi, show ¬ (65 ≤ b.val ∧ b.val ≤ 90) by omega]
    · have hv : 65 ≤ b.val ∧ b.val ≤ 90 := by scalar_tac
      simp only [hlo, hhi, hv, and_self, ↓reduceIte]
      have hs := U8.add_spec (x := b) (y := 32#u8) (by scalar_tac)
      obtain ⟨v, he, hv'⟩ : ∃ v, b + 32#u8 = ok v ∧ v.val = b.val + 32 := by
        cases h : b + 32#u8 <;> simp_all
      rw [he]
      congr 1
      apply UScalar.eq_of_val_eq
      rw [Wire.byte_val]
      have hb := Wire.val_lt b
      omega

theorem label_valid_effect (l : Slice U8) :
    fictionet_proto_domain_names.label_valid l = ok (labelOk l.val) := by
  simp only [fictionet_proto_domain_names.label_valid, core.slice.Slice.is_empty, Slice.len,
    bind_ok, labelOk]
  split <;> rename_i h
  · have hz : l.val.length = 0 := by scalar_tac
    simp [hz]
  · have hz : l.val.length ≠ 0 := by scalar_tac
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro hv; exact ⟨by omega, by scalar_tac⟩
    · intro hv; scalar_tac

theorem case_equal_loop_body_effect (a b : Slice U8) (i : Usize)
    (hlen : a.val.length = b.val.length) :
    fictionet_proto_domain_names.case_equal_loop.body a b i =
      if h : i.val < a.val.length then
        if foldByte a.val[i.val] = foldByte b.val[i.val] then
          do let j ← i + 1#usize; ok (cont j)
        else ok (done false)
      else ok (done true) := by
  unfold fictionet_proto_domain_names.case_equal_loop.body
  by_cases h : i.val < a.val.length
  · have hi : i < Slice.len a := by scalar_tac
    have hb : i.val < b.val.length := by omega
    simp only [hi, h, ↓reduceDIte, ↓reduceIte, index_at a i h, index_at b i hb, bind_ok,
      fold_case_effect, bne_iff_ne, ite_not]
  · have hi : ¬ i < Slice.len a := by scalar_tac
    simp [hi, h]

theorem case_equal_loop_effect (a b : Slice U8) (i : Usize)
    (hlen : a.val.length = b.val.length) (hi : i.val ≤ a.val.length) :
    fictionet_proto_domain_names.case_equal_loop a b i =
      ok (caseEq (a.val.drop i.val) (b.val.drop i.val)) := by
  generalize hk : a.val.length - i.val = k
  induction k using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    rw [fictionet_proto_domain_names.case_equal_loop, loop, case_equal_loop_body_effect a b i hlen]
    by_cases h : i.val < a.val.length
    · simp only [h, ↓reduceDIte]
      have hb : i.val < b.val.length := by omega
      have haDrop : a.val.drop i.val = a.val[i.val] :: a.val.drop (i.val + 1) :=
        List.drop_eq_getElem_cons h
      have hbDrop : b.val.drop i.val = b.val[i.val] :: b.val.drop (i.val + 1) :=
        List.drop_eq_getElem_cons hb
      by_cases he : foldByte a.val[i.val] = foldByte b.val[i.val]
      · simp only [he, ↓reduceIte]
        obtain ⟨j, hj, hjv⟩ := add_one i (by scalar_tac)
        simp only [hj, bind_ok]
        have ht := ih (a.val.length - j.val) (by omega) j (by omega) rfl
        rw [← fictionet_proto_domain_names.case_equal_loop, ht, haDrop, hbDrop]
        simp only [caseEq, List.map_cons, List.cons_beq_cons, he, beq_self_eq_true, Bool.true_and,
          hjv]
      · simp only [he, ↓reduceIte, bind_ok]
        rw [haDrop, hbDrop]
        simp only [caseEq, List.map_cons, List.cons_beq_cons, beq_eq_false_iff_ne.mpr he,
          Bool.false_and]
    · have hz : i.val = a.val.length := by omega
      simp [caseEq, hz, ← hlen]

theorem case_equal_effect (a b : Slice U8) :
    fictionet_proto_domain_names.case_equal a b = ok (caseEq a.val b.val) := by
  unfold fictionet_proto_domain_names.case_equal
  by_cases hlen : a.val.length = b.val.length
  · have he : Slice.len a = Slice.len b := by scalar_tac
    simp only [he, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    simpa using case_equal_loop_effect a b 0#usize hlen (by simp)
  · have hn : a.val.map foldByte ≠ b.val.map foldByte := by
      intro h
      have := congrArg List.length h
      simp only [List.length_map] at this
      exact hlen this
    simp [hlen, caseEq, hn]

theorem label_bytes_effect (l : fictionet_proto_domain_names.Label) :
    fictionet_proto_domain_names.Label.Insts.Fictionet_proto_domain_namesLabelBytes.bytes l =
      ok l.octets := by rfl

theorem name_valid_loop_body_effect (ls : Slice fictionet_proto_domain_names.Label) (i size : Usize)
    (hs : size.val ≤ 255) :
    fictionet_proto_domain_names.name_valid_loop.body labelInst ls i size =
      if i < Slice.len ls then do
        let l ← Slice.index_usize ls i
        if labelOk l.octets.val then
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
    simp only [label_bytes_effect, bind_ok, label_valid_effect]
    by_cases hv : labelOk l.octets.val = true
    · simp only [hv, ↓reduceIte]
      obtain ⟨remaining, hr, hrv⟩ := sub_ok 255#usize size (by scalar_tac)
      simp only [hr, bind_ok]
      by_cases hl : l.octets.val.length < 255 - size.val
      · have hn : ¬ Slice.len l.octets >= remaining := by scalar_tac
        simp only [hl, hn, ↓reduceIte]
      · have hn : Slice.len l.octets >= remaining := by scalar_tac
        simp only [hl, hn, ↓reduceIte]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
  · simp only [hi, ↓reduceIte]

theorem name_valid_loop_effect (ls : Slice fictionet_proto_domain_names.Label) (i size : Usize)
    (hi : i.val ≤ ls.val.length) (hs : size.val ≤ 255) :
    fictionet_proto_domain_names.name_valid_loop labelInst ls i size =
      ok (((labelList ls).drop i.val).all labelOk &&
        decide ((((labelList ls).drop i.val).map (fun l => l.length + 1)).sum + size.val ≤ 255)) := by
  generalize hk : ls.val.length - i.val = k
  induction k using Nat.strong_induction_on generalizing i size with
  | _ k ih =>
    rw [fictionet_proto_domain_names.name_valid_loop, loop]
    simp only []
    rw [name_valid_loop_body_effect ls i size hs]
    by_cases h : i.val < ls.val.length
    · have hi' : i < Slice.len ls := by scalar_tac
      have hx : Slice.index_usize ls i = ok ls.val[i.val] := by
        have hspec := Slice.index_usize_spec ls i h
        cases he : Slice.index_usize ls i <;> simp_all
      simp only [hi', ↓reduceIte, hx, bind_ok]
      have hd : (labelList ls).drop i.val = ls.val[i.val].octets.val ::
          (labelList ls).drop (i.val + 1) := by
        simp only [labelList]
        rw [← List.map_drop, List.drop_eq_getElem_cons h, List.map_cons, List.map_drop]
      rw [hd]
      by_cases hv : labelOk ls.val[i.val].octets.val = true
      · simp only [hv, ↓reduceIte, List.all_cons, Bool.true_and, List.map_cons, List.sum_cons]
        by_cases hl : ls.val[i.val].octets.val.length < 255 - size.val
        · simp only [hl, ↓reduceIte]
          obtain ⟨n, hn, hnv⟩ := add_one (Slice.len ls.val[i.val].octets) (by scalar_tac)
          obtain ⟨total, ht, htv⟩ := add_ok size n (by scalar_tac)
          obtain ⟨j, hj, hjv⟩ := add_one i (by scalar_tac)
          simp only [hn, ht, hj, bind_ok]
          have hlen_eq : (Slice.len ls.val[i.val].octets).val = ls.val[i.val].octets.val.length :=
            Slice.len_val _
          rw [← fictionet_proto_domain_names.name_valid_loop,
            ih (ls.val.length - j.val) (by omega) j total (by omega) (by omega) rfl]
          simp only [hjv, htv, hnv, Slice.len_val]
          simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        · have hn : ¬ (ls.val[i.val].octets.val.length + 1 +
              ((labelList ls).drop (i.val + 1) |>.map (fun l => l.length + 1)).sum) +
              size.val ≤ 255 := by omega
          simp only [hl, ↓reduceIte, bind_ok, decide_eq_false hn, Bool.and_false]
      · simp [hv, List.all_cons]
    · have hz : i.val = ls.val.length := by omega
      have hi' : ¬ i < Slice.len ls := by scalar_tac
      simp [hi', labelList, hz, hs]

theorem name_valid_effect (ls : Slice fictionet_proto_domain_names.Label) :
    fictionet_proto_domain_names.name_valid labelInst ls = ok (nameOk (labelList ls)) := by
  rw [fictionet_proto_domain_names.name_valid, name_valid_loop_effect ls 0#usize 1#usize (by simp) (by decide)]
  simp [nameOk]

theorem same_name_loop_body_effect (a b : Slice fictionet_proto_domain_names.Label) (i : Usize)
    (hlen : a.val.length = b.val.length) :
    fictionet_proto_domain_names.same_name_loop.body labelInst a b i =
      if h : i.val < a.val.length then
        if caseEq a.val[i.val].octets.val b.val[i.val].octets.val then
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
      label_bytes_effect, case_equal_effect]
  · have hi : ¬ i < Slice.len a := by scalar_tac
    simp [hi, h]

theorem same_name_loop_effect (a b : Slice fictionet_proto_domain_names.Label) (i : Usize)
    (hlen : a.val.length = b.val.length) (hi : i.val ≤ a.val.length) :
    fictionet_proto_domain_names.same_name_loop labelInst a b i =
      ok (sameNameOk ((labelList a).drop i.val) ((labelList b).drop i.val)) := by
  generalize hk : a.val.length - i.val = k
  induction k using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    rw [fictionet_proto_domain_names.same_name_loop, loop, same_name_loop_body_effect a b i hlen]
    by_cases h : i.val < a.val.length
    · simp only [h, ↓reduceDIte]
      have hb : i.val < b.val.length := by omega
      have haDrop : (labelList a).drop i.val = a.val[i.val].octets.val :: (labelList a).drop (i.val + 1) := by
        simp only [labelList]
        rw [← List.map_drop, List.drop_eq_getElem_cons h, List.map_cons, List.map_drop]
      have hbDrop : (labelList b).drop i.val = b.val[i.val].octets.val :: (labelList b).drop (i.val + 1) := by
        simp only [labelList]
        rw [← List.map_drop, List.drop_eq_getElem_cons hb, List.map_cons, List.map_drop]
      by_cases he : caseEq a.val[i.val].octets.val b.val[i.val].octets.val = true
      · simp only [he, ↓reduceIte]
        obtain ⟨j, hj, hjv⟩ := add_one i (by scalar_tac)
        simp only [hj, bind_ok]
        rw [← fictionet_proto_domain_names.same_name_loop, ih (a.val.length - j.val) (by omega) j (by omega) rfl]
        rw [haDrop, hbDrop]
        simp only [caseEq] at he
        simp only [sameNameOk, List.map_cons, List.cons_beq_cons, hjv, he, Bool.true_and]
      · have hf : caseEq a.val[i.val].octets.val b.val[i.val].octets.val = false :=
          Bool.eq_false_iff.mpr he
        simp only [hf, Bool.false_eq_true, ↓reduceIte, bind_ok]
        rw [haDrop, hbDrop]
        simp only [sameNameOk, List.map_cons, List.cons_beq_cons,
          show (a.val[i.val].octets.val.map foldByte == b.val[i.val].octets.val.map foldByte) = false from hf,
          Bool.false_and]
    · have hz : i.val = a.val.length := by omega
      simp [sameNameOk, labelList, hz, ← hlen]

theorem same_name_effect (a b : Slice fictionet_proto_domain_names.Label) :
    fictionet_proto_domain_names.same_name labelInst a b =
      ok (sameNameOk (labelList a) (labelList b)) := by
  unfold fictionet_proto_domain_names.same_name
  by_cases hlen : a.val.length = b.val.length
  · have he : Slice.len a = Slice.len b := by scalar_tac
    simp only [he, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    simpa using same_name_loop_effect a b 0#usize hlen (by simp)
  · have hn : (labelList a).map (List.map foldByte) ≠ (labelList b).map (List.map foldByte) := by
      intro h
      have := congrArg List.length h
      simp only [labelList, List.length_map] at this
      exact hlen this
    simp [hlen, sameNameOk, hn]

end DomainNamesProofs.Effect
