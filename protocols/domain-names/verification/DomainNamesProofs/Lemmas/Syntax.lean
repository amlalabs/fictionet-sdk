module

public import DomainNamesProofs.Lemmas.Proofs
public import DomainNamesProofs.Lemmas.SyntaxFacts

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_proto_domain_names

namespace DomainNameSyntax

set_option backward.isDefEq.respectTransparency false

theorem letter_spec (b : U8) : fictionet_proto_domain_names.letter b = ok (DomainNames.letter b) := by
  unfold fictionet_proto_domain_names.letter
  repeat' split
  all_goals congr 1
  all_goals apply Bool.eq_iff_iff.mpr
  all_goals simp only [DomainNames.letter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  all_goals scalar_tac

theorem digit_spec (b : U8) : fictionet_proto_domain_names.digit b = ok (DomainNames.digit b) := by
  unfold fictionet_proto_domain_names.digit
  split
  all_goals congr 1
  all_goals apply Bool.eq_iff_iff.mpr
  all_goals simp only [DomainNames.digit, Bool.and_eq_true, decide_eq_true_eq]
  all_goals scalar_tac

theorem alnum_spec (b : U8) : fictionet_proto_domain_names.alnum b = ok (DomainNames.alnum b) := by
  simp only [fictionet_proto_domain_names.alnum, letter_spec, digit_spec, bind_ok, DomainNames.alnum]

theorem label_characters_loop_body_spec (s : Slice U8) (i : Usize) :
    fictionet_proto_domain_names.label_characters_loop.body s i =
      if h : i.val < s.val.length then
        if DomainNames.alnum s.val[i.val] || (s.val[i.val].val == 45) then
          do let j ← i + 1#usize; ok (cont j)
        else ok (done false)
      else ok (done true) := by
  unfold fictionet_proto_domain_names.label_characters_loop.body
  by_cases h : i.val < s.val.length
  · have hi : i < Slice.len s := by scalar_tac
    have hx : Slice.index_usize s i = ok s.val[i.val] := by
      have hs := Slice.index_usize_spec s i h
      cases he : Slice.index_usize s i <;> simp_all
    have heq : decide (s.val[i.val] = 45#u8) = (s.val[i.val].val == 45) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, beq_iff_eq]
      scalar_tac
    simp only [hi, h, ↓reduceIte, ↓reduceDIte, hx, bind_ok, alnum_spec, heq]
  · have hi : ¬ i < Slice.len s := by scalar_tac
    simp only [hi, h, ↓reduceIte, ↓reduceDIte]

theorem label_characters_loop_spec (s : Slice U8) (i : Usize)
    (hi : i.val ≤ s.val.length) :
    fictionet_proto_domain_names.label_characters_loop s i =
      ok ((s.val.drop i.val).all (fun b => DomainNames.alnum b || (b.val == 45))) := by
  generalize hk : s.val.length - i.val = k
  induction k using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    rw [fictionet_proto_domain_names.label_characters_loop, loop, label_characters_loop_body_spec]
    by_cases h : i.val < s.val.length
    · simp only [h, ↓reduceDIte]
      rw [List.drop_eq_getElem_cons h]
      by_cases hv : (DomainNames.alnum s.val[i.val] || (s.val[i.val].val == 45)) = true
      · simp only [hv, ↓reduceIte, List.all_cons, Bool.true_and]
        obtain ⟨j, hj, hjv⟩ : ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
          have hs := Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)
          cases he : i + 1#usize <;> simp_all
        simp only [hj, bind_ok]
        rw [← fictionet_proto_domain_names.label_characters_loop,
          ih (s.val.length - j.val) (by omega) j (by omega) rfl, hjv]
      · have hf := Bool.eq_false_iff.mpr hv
        simp only [hf, Bool.false_eq_true, ↓reduceIte, bind_ok, List.all_cons, Bool.false_and]
    · have hz : i.val = s.val.length := by omega
      simp [hz]

theorem label_characters_spec (s : Slice U8) :
    fictionet_proto_domain_names.label_characters s =
      ok (s.val.all (fun b => DomainNames.alnum b || (b.val == 45))) := by
  simpa [fictionet_proto_domain_names.label_characters] using
    label_characters_loop_spec s 0#usize (by simp)

theorem host_label_spec (s : Slice U8) :
    fictionet_proto_domain_names.host_label s = ok (DomainNames.hostLabel s.val) := by
  rw [fictionet_proto_domain_names.host_label, DomainNameProofs.label_valid_spec]
  by_cases hv : DomainNames.labelValid s.val = true
  · have hlen : 1 ≤ s.val.length ∧ s.val.length ≤ 63 := by
      simpa [DomainNames.labelValid] using hv
    have hx : Slice.index_usize s 0#usize = ok s.val[0] := by
      have hs := Slice.index_usize_spec s 0#usize (by scalar_tac)
      cases he : Slice.index_usize s 0#usize <;> simp_all
    obtain ⟨last, hl, hlv⟩ : ∃ last, Slice.len s - 1#usize = ok last ∧
        last.val = s.val.length - 1 := by
      have hs := Usize.sub_spec (x := Slice.len s) (y := 1#usize) (by scalar_tac)
      cases he : Slice.len s - 1#usize <;> simp_all
    have hlast : last.val < s.val.length := by omega
    have hy : Slice.index_usize s last = ok s.val[last.val] := by
      have hs := Slice.index_usize_spec s last hlast
      cases he : Slice.index_usize s last <;> simp_all
    simp only [hv, ↓reduceIte, bind_ok, hx, hy, hl, alnum_spec, label_characters_spec,
      DomainNames.hostLabel, Bool.true_and, List.head?_eq_getElem?, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega : 0 < s.val.length),
      List.getElem?_eq_getElem (by omega : s.val.length - 1 < s.val.length), Option.any_some]
    simp only [hlv]
    by_cases ha : DomainNames.alnum s.val[0] = true <;>
      by_cases hb : DomainNames.alnum s.val[s.val.length - 1] = true <;> simp_all
  · have hf := Bool.eq_false_iff.mpr hv
    simp only [hf, Bool.false_eq_true, ↓reduceIte, bind_ok, DomainNames.hostLabel, Bool.false_and]

theorem preferred_label_spec (s : Slice U8) :
    fictionet_proto_domain_names.preferred_label s = ok (DomainNames.preferredLabel s.val) := by
  rw [fictionet_proto_domain_names.preferred_label, host_label_spec]
  by_cases hv : DomainNames.hostLabel s.val = true
  · have hlv := DomainNameSyntaxFacts.textLabel_valid false s.val hv
    have hlen : 0 < s.val.length := by
      simp [DomainNames.labelValid] at hlv
      omega
    have hx : Slice.index_usize s 0#usize = ok s.val[0] := by
      have hs := Slice.index_usize_spec s 0#usize (by scalar_tac)
      cases he : Slice.index_usize s 0#usize <;> simp_all
    simp only [hv, ↓reduceIte, bind_ok, hx, letter_spec, DomainNames.preferredLabel,
      Bool.true_and, List.head?_eq_getElem?, List.getElem?_eq_getElem hlen, Option.any_some]
  · have hf := Bool.eq_false_iff.mpr hv
    simp only [hf, Bool.false_eq_true, ↓reduceIte, bind_ok, DomainNames.preferredLabel, Bool.false_and]

#print axioms host_label_spec
#print axioms preferred_label_spec

theorem boundary_loop_body_spec (s : Slice U8) (separator : U8) (i : Usize) :
    fictionet_proto_domain_names.boundary_loop.body s separator i =
      if h : i.val < s.val.length then
        if s.val[i.val] = separator then ok (done i)
        else do let j ← i + 1#usize; ok (cont j)
      else ok (done i) := by
  unfold fictionet_proto_domain_names.boundary_loop.body
  by_cases h : i.val < s.val.length
  · have hi : i < Slice.len s := by scalar_tac
    have hx : Slice.index_usize s i = ok s.val[i.val] := by
      have hs := Slice.index_usize_spec s i h
      cases he : Slice.index_usize s i <;> simp_all
    simp only [hi, h, ↓reduceIte, ↓reduceDIte, hx, bind_ok]
  · have hi : ¬ i < Slice.len s := by scalar_tac
    simp only [hi, h, ↓reduceIte, ↓reduceDIte]

theorem boundary_loop_spec (s : Slice U8) (separator : U8) (i : Usize) :
    ∃ last, fictionet_proto_domain_names.boundary_loop s separator i = ok last ∧
      last.val = i.val + ((s.val.drop i.val).takeWhile (fun b => b.val != separator.val)).length := by
  generalize hk : s.val.length - i.val = k
  induction k using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    rw [fictionet_proto_domain_names.boundary_loop, loop, boundary_loop_body_spec]
    by_cases h : i.val < s.val.length
    · simp only [h, ↓reduceDIte]
      by_cases he : s.val[i.val] = separator
      · refine ⟨i, by simp only [he, ↓reduceIte, bind_ok], ?_⟩
        have hv : s.val[i.val].val = separator.val := congrArg UScalar.val he
        rw [List.drop_eq_getElem_cons h]
        simp only [List.takeWhile_cons, hv, bne_self_eq_false, Bool.false_eq_true,
          ↓reduceIte, List.length_nil, Nat.add_zero]
      · simp only [he, ↓reduceIte]
        have hv : s.val[i.val].val ≠ separator.val := by
          intro hh
          exact he (UScalar.eq_of_val_eq hh)
        obtain ⟨j, hj, hjv⟩ : ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
          have hs := Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)
          cases hh : i + 1#usize <;> simp_all
        obtain ⟨last, hl, hlv⟩ := ih (s.val.length - j.val) (by omega) j rfl
        refine ⟨last, ?_, ?_⟩
        · simp only [hj, bind_ok]
          rw [← fictionet_proto_domain_names.boundary_loop, hl]
        · rw [List.drop_eq_getElem_cons h]
          simpa only [List.takeWhile_cons, show (s.val[i.val].val != separator.val) = true by simp [hv],
            ↓reduceIte, List.length_cons, hjv, Nat.add_assoc, Nat.add_comm,
            Nat.add_left_comm] using hlv
    · refine ⟨i, by simp only [h, ↓reduceDIte, bind_ok], ?_⟩
      have hd : s.val.drop i.val = [] := List.drop_eq_nil_iff.mpr (by omega)
      simp only [hd, List.takeWhile_nil, List.length_nil, Nat.add_zero]

theorem boundary_spec (s : Slice U8) (start : Usize) (separator : U8) :
    ∃ last, fictionet_proto_domain_names.boundary s start separator = ok last ∧
      last.val = start.val + ((s.val.drop start.val).takeWhile (fun b => b.val != separator.val)).length :=
  boundary_loop_spec s separator start

theorem text_label_spec (s : Slice U8) (first last : Usize) (preferred : Bool)
    (hstart : first.val ≤ last.val) (hend : last.val ≤ s.val.length) :
    fictionet_proto_domain_names.text_label s first last preferred =
      ok (DomainNameSyntaxFacts.textLabel preferred ((s.val.drop first.val).take (last.val - first.val))) := by
  have hs := core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    (α := U8) { start := first, «end» := last } s (by scalar_tac) (by scalar_tac)
  obtain ⟨part, hp, hpv⟩ : ∃ part,
      core.slice.index.SliceIndexRangeUsizeSlice.index { start := first, «end» := last } s = ok part ∧
      part.val = (s.val.drop first.val).take (last.val - first.val) := by
    cases he : core.slice.index.SliceIndexRangeUsizeSlice.index
        { start := first, «end» := last } s <;> simp_all
    rfl
  cases preferred <;> simp only [fictionet_proto_domain_names.text_label, Bool.false_eq_true, ↓reduceIte,
    Slice.index_SliceIndexRangeUsizeSliceInst, hp, bind_ok, host_label_spec,
    preferred_label_spec, hpv, DomainNameSyntaxFacts.textLabel]

theorem text_name_loop_body_spec (s : Slice U8) (preferred : Bool) (start : Usize)
    (hstart : start.val ≤ s.val.length) :
    ∃ last, last.val = start.val +
        ((s.val.drop start.val).takeWhile (fun b => b.val != 46)).length ∧
      fictionet_proto_domain_names.text_name_loop.body s preferred start =
        if DomainNameSyntaxFacts.textLabel preferred
            ((s.val.drop start.val).takeWhile (fun b => b.val != 46)) then
          if last = Slice.len s then ok (done true)
          else do let j ← last + 1#usize; ok (cont j)
        else ok (done false) := by
  obtain ⟨last, hl, hlv0⟩ := boundary_spec s start 46#u8
  have hlv : last.val = start.val +
      ((s.val.drop start.val).takeWhile (fun b => b.val != 46)).length := by
    simpa using hlv0
  have hlen := (List.takeWhile_prefix (fun b : U8 => b.val != 46)
    (l := s.val.drop start.val)).length_le
  have hr : start.val ≤ last.val ∧ last.val ≤ s.val.length := by
    simp only [List.length_drop] at hlen
    omega
  have hpart : (s.val.drop start.val).take (last.val - start.val) =
      (s.val.drop start.val).takeWhile (fun b => b.val != 46) := by
    have hn : last.val - start.val =
        ((s.val.drop start.val).takeWhile (fun b => b.val != 46)).length := by omega
    rw [hn]
    exact (List.prefix_iff_eq_take.mp (List.takeWhile_prefix _)).symm
  refine ⟨last, hlv, ?_⟩
  simp only [fictionet_proto_domain_names.text_name_loop.body, hl, bind_ok,
    text_label_spec s start last preferred hr.1 hr.2, hpart]

theorem text_name_loop_spec (s : Slice U8) (preferred : Bool) (start : Usize)
    (hstart : start.val ≤ s.val.length) :
    fictionet_proto_domain_names.text_name_loop s preferred start =
      ok ((DomainNames.labels (s.val.drop start.val)).all (DomainNameSyntaxFacts.textLabel preferred)) := by
  generalize hk : s.val.length - start.val = k
  induction k using Nat.strong_induction_on generalizing start with
  | _ k ih =>
    obtain ⟨last, hlv, hb⟩ := text_name_loop_body_spec s preferred start hstart
    have hlen := (List.takeWhile_prefix (fun b : U8 => b.val != 46)
      (l := s.val.drop start.val)).length_le
    have hr : start.val ≤ last.val ∧ last.val ≤ s.val.length := by
      simp only [List.length_drop] at hlen
      omega
    rw [fictionet_proto_domain_names.text_name_loop, loop, hb]
    rw [DomainNameSyntaxFacts.labels_split]
    by_cases he : last = Slice.len s
    · have heq : last.val = s.val.length := by scalar_tac
      have hp : (s.val.drop start.val).takeWhile (fun b => b.val != 46) = s.val.drop start.val := by
        apply (List.takeWhile_prefix _).eq_of_length
        simp only [List.length_drop]
        omega
      simp only [he, ↓reduceIte, hp]
      split <;> simp_all
    · have hlast : last.val < s.val.length := by
        have hn : last.val ≠ s.val.length := by
          intro heq
          exact he (UScalar.eq_of_val_eq (by scalar_tac))
        omega
      have hn : ((s.val.drop start.val).takeWhile (fun b => b.val != 46)).length <
          (s.val.drop start.val).length := by simp only [List.length_drop]; omega
      simp only [he, hn, ↓reduceIte, List.all_cons]
      by_cases hv : DomainNameSyntaxFacts.textLabel preferred
          ((s.val.drop start.val).takeWhile (fun b => b.val != 46)) = true
      · simp only [hv, ↓reduceIte, Bool.true_and]
        obtain ⟨j, hj, hjv⟩ : ∃ j, last + 1#usize = ok j ∧ j.val = last.val + 1 := by
          have hs := Usize.add_spec (x := last) (y := 1#usize) (by scalar_tac)
          cases hh : last + 1#usize <;> simp_all
        simp only [hj, bind_ok]
        rw [← fictionet_proto_domain_names.text_name_loop,
          ih (s.val.length - j.val) (by omega) j (by omega) rfl]
        have hd : (s.val.drop start.val).drop
            (((s.val.drop start.val).takeWhile (fun b => b.val != 46)).length + 1) = s.val.drop j.val := by
          rw [List.drop_drop]
          congr 1
          omega
        rw [hd]
      · have hf := Bool.eq_false_iff.mpr hv
        simp only [hf, Bool.false_eq_true, ↓reduceIte, bind_ok, Bool.false_and]

theorem text_name_spec (s : Slice U8) (preferred : Bool) :
    fictionet_proto_domain_names.text_name s preferred = ok (decide (s.val.length ≤ 253) &&
      (DomainNames.labels s.val).all (DomainNameSyntaxFacts.textLabel preferred)) := by
  unfold fictionet_proto_domain_names.text_name
  by_cases h : s.val.length ≤ 253
  · have hn : ¬ Slice.len s > 253#usize := by scalar_tac
    simp only [hn, ↓reduceIte, h, decide_true, Bool.true_and]
    simpa using text_name_loop_spec s preferred 0#usize (by simp)
  · have hn : Slice.len s > 253#usize := by scalar_tac
    simp only [hn, ↓reduceIte, h, decide_false, Bool.false_and]

theorem host_name_spec (s : Slice U8) :
    fictionet_proto_domain_names.host_name s = ok (DomainNames.hostName s.val) := by
  rw [fictionet_proto_domain_names.host_name, text_name_spec, DomainNameSyntaxFacts.host_name]

#print axioms host_name_spec

theorem preferred_name_spec (s : Slice U8) :
    fictionet_proto_domain_names.preferred_name s = ok (DomainNames.preferredName s.val) := by
  rw [fictionet_proto_domain_names.preferred_name, DomainNameSyntaxFacts.preferred_name]
  by_cases hlen : s.val.length = 1
  · have hl : Slice.len s = 1#usize := by scalar_tac
    have hx : Slice.index_usize s 0#usize = ok s.val[0] := by
      have hs := Slice.index_usize_spec s 0#usize (by scalar_tac)
      cases he : Slice.index_usize s 0#usize <;> simp_all
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hlen
    simp only [hl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hx, bind_ok,
      text_name_spec, hb, List.getElem_cons_zero,
      show Wire.byte 32 = 32#u8 by decide, List.cons_beq_cons, beq_self_eq_true, Bool.and_true]
    by_cases he : b = 32#u8 <;> simp [he]
  · have hl : Slice.len s ≠ 1#usize := by scalar_tac
    have hn : s.val ≠ [Wire.byte 32] := by
      intro hh
      have h := congrArg List.length hh
      simp only [List.length_cons, List.length_nil] at h
      exact hlen h
    simp [hl, text_name_spec, hn]

/-- Where the name before one final root dot ends: the prefix it leaves is
the spec's `withoutRootDot`. -/
theorem root_dot_start_spec (s : Slice U8) :
    ∃ i, fictionet_proto_domain_names.root_dot_start s = ok i ∧ i.val ≤ s.val.length ∧
      s.val.take i.val = DomainNames.withoutRootDot s.val := by
  unfold fictionet_proto_domain_names.root_dot_start
  simp only [core.slice.Slice.is_empty, bind_ok, Slice.length]
  by_cases hlen : s.val.length = 0
  · have he : s.val = [] := List.length_eq_zero_iff.mp hlen
    refine ⟨0#usize, by simp [hlen], by simp, ?_⟩
    simp only [he]
    rfl
  · simp only [hlen, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨last, hl, hlv⟩ : ∃ last, Slice.len s - 1#usize = ok last ∧
        last.val = s.val.length - 1 := by
      have hs := Usize.sub_spec (x := Slice.len s) (y := 1#usize) (by scalar_tac)
      cases he : Slice.len s - 1#usize <;> simp_all
    have hlast : last.val < s.val.length := by omega
    have hx : Slice.index_usize s last = ok s.val[last.val] := by
      have hs := Slice.index_usize_spec s last hlast
      cases he : Slice.index_usize s last <;> simp_all
    have hget : s.val.getLast? = some s.val[last.val] := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      simp only [hlv]
    simp only [hl, hx, bind_ok]
    by_cases hb : s.val[last.val] = 46#u8
    · refine ⟨last, by simp only [hb, ↓reduceIte], by omega, ?_⟩
      simp only [DomainNames.withoutRootDot, hget, hb, show Wire.byte 46 = 46#u8 by decide,
        beq_self_eq_true, ↓reduceIte, List.dropLast_eq_take]
      rw [hlv]
    · refine ⟨Slice.len s, by simp only [hb, ↓reduceIte], by scalar_tac, ?_⟩
      have hne : (some s.val[last.val] == some (Wire.byte 46)) = false := by
        simp only [show Wire.byte 46 = 46#u8 by decide, beq_eq_false_iff_ne, ne_eq,
          Option.some.injEq]
        exact hb
      simp only [DomainNames.withoutRootDot, hget, hne, Bool.false_eq_true, ↓reduceIte,
        Slice.len_val, List.take_length]

theorem absolute_host_name_spec (s : Slice U8) :
    fictionet_proto_domain_names.absolute_host_name s = ok (DomainNames.absoluteHostName s.val) := by
  obtain ⟨i, hi, hle, htake⟩ := root_dot_start_spec s
  have hs := core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
    (α := U8) { «end» := i } s (by scalar_tac)
  obtain ⟨part, hp, hpv⟩ : ∃ part,
      core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := i } s = ok part ∧
      part.val = s.val.take i.val := by
    cases he : core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := i } s <;> simp_all
  simp only [fictionet_proto_domain_names.absolute_host_name, hi, bind_ok,
    Slice.index_SliceIndexRangeToUsizeSliceInst, hp, host_name_spec, hpv, htake]
  rfl

#print axioms preferred_name_spec
#print axioms absolute_host_name_spec

/-- `u16::from` on a `u8` is the zero-extending cast `as u16`. -/
theorem from_u8 (x : U8) : core.convert.num.FromU16U8.from x = UScalar.cast .U16 x := rfl

theorem decimal_label_loop_body_spec (s : Slice U8) (value : U16) (i : Usize) :
    fictionet_proto_domain_names.decimal_label_loop.body s value i =
      if h : i.val < s.val.length then
        if DomainNames.digit s.val[i.val] then do
          let m ← value * 10#u16
          let d ← s.val[i.val] - 48#u8
          let n ← m + UScalar.cast .U16 d
          if n > 255#u16 then ok (done false)
          else do let j ← i + 1#usize; ok (cont (n, j))
        else ok (done false)
      else ok (done true) := by
  unfold fictionet_proto_domain_names.decimal_label_loop.body
  by_cases h : i.val < s.val.length
  · have hi : i < Slice.len s := by scalar_tac
    have hx : Slice.index_usize s i = ok s.val[i.val] := by
      have hs := Slice.index_usize_spec s i h
      cases he : Slice.index_usize s i <;> simp_all
    simp only [hi, h, ↓reduceIte, ↓reduceDIte, hx, bind_ok, digit_spec, lift, from_u8]
  · have hi : ¬ i < Slice.len s := by scalar_tac
    simp only [hi, h, ↓reduceIte, ↓reduceDIte]

theorem decimal_label_loop_spec (s : Slice U8) (value : U16) (i : Usize)
    (hvalue : value.val ≤ 255) (hi : i.val ≤ s.val.length) :
    fictionet_proto_domain_names.decimal_label_loop s value i = ok ((s.val.drop i.val).all DomainNames.digit &&
      decide ((s.val.drop i.val).foldl (fun acc b => acc * 10 + (b.val - 48)) value.val ≤ 255)) := by
  generalize hk : s.val.length - i.val = k
  induction k using Nat.strong_induction_on generalizing i value with
  | _ k ih =>
    rw [fictionet_proto_domain_names.decimal_label_loop, loop]
    simp only []
    rw [decimal_label_loop_body_spec]
    by_cases h : i.val < s.val.length
    · simp only [h, ↓reduceDIte]
      rw [List.drop_eq_getElem_cons h]
      by_cases hd : DomainNames.digit s.val[i.val] = true
      · have hdb : 48 ≤ s.val[i.val].val ∧ s.val[i.val].val ≤ 57 := by
          simpa [DomainNames.digit] using hd
        simp only [hd, ↓reduceIte, List.all_cons, Bool.true_and, List.foldl_cons]
        obtain ⟨m, hm, hmv⟩ : ∃ m, value * 10#u16 = ok m ∧ m.val = value.val * 10 := by
          have hs := U16.mul_spec (x := value) (y := 10#u16) (by scalar_tac)
          cases he : value * 10#u16 <;> simp_all
        obtain ⟨d, hdiff, hdv⟩ : ∃ d, s.val[i.val] - 48#u8 = ok d ∧ d.val = s.val[i.val].val - 48 := by
          have hs := U8.sub_spec (x := s.val[i.val]) (y := 48#u8) (by scalar_tac)
          cases he : s.val[i.val] - 48#u8 <;> simp_all
        obtain ⟨n, hn, hnv⟩ : ∃ n, m + UScalar.cast .U16 d = ok n ∧
            n.val = value.val * 10 + (s.val[i.val].val - 48) := by
          have hs := U16.add_spec (x := m) (y := UScalar.cast .U16 d) (by scalar_tac)
          cases he : m + UScalar.cast .U16 d <;> simp_all
        simp only [hm, hdiff, hn, bind_ok]
        by_cases hnv' : n.val ≤ 255
        · have hcmp : ¬ n > 255#u16 := by scalar_tac
          simp only [hcmp, ↓reduceIte]
          obtain ⟨j, hj, hjv⟩ : ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
            have hs := Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)
            cases he : i + 1#usize <;> simp_all
          simp only [hj, bind_ok]
          rw [← fictionet_proto_domain_names.decimal_label_loop,
            ih (s.val.length - j.val) (by omega) n j hnv' (by omega) rfl, hjv, hnv]
        · have hcmp : n > 255#u16 := by scalar_tac
          have hg := DomainNameSyntaxFacts.decimal_growth (s.val.drop (i.val + 1)) n.val
          have hfalse : ¬ (s.val.drop (i.val + 1)).foldl
              (fun acc b => acc * 10 + (b.val - 48))
              (value.val * 10 + (s.val[i.val].val - 48)) ≤ 255 := by
            rw [← hnv]
            intro hle
            exact hnv' (Nat.le_trans hg hle)
          simp only [hcmp, ↓reduceIte, bind_ok, decide_eq_false hfalse, Bool.and_false]
      · have hf := Bool.eq_false_iff.mpr hd
        simp only [hf, Bool.false_eq_true, ↓reduceIte, bind_ok, List.all_cons, Bool.false_and]
    · have hz : i.val = s.val.length := by omega
      simp [hz, hvalue]

theorem decimal_label_spec (s : Slice U8) :
    fictionet_proto_domain_names.decimal_label s = ok (DomainNameSyntaxFacts.decimalLabel s.val) := by
  unfold fictionet_proto_domain_names.decimal_label
  simp only [core.slice.Slice.is_empty, bind_ok, Slice.length]
  by_cases h : s.val.length = 0
  · have he : s.val = [] := List.length_eq_zero_iff.mp h
    simp [he, DomainNameSyntaxFacts.decimalLabel]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [decimal_label_loop_spec s 0#u16 0#usize (by decide) (by simp)]
    have he : s.val.isEmpty = false := by
      cases hv : s.val with
      | nil => simp_all
      | cons b rest => rfl
    simp [DomainNameSyntaxFacts.decimalLabel, he]

theorem dec_octet_spec (s : Slice U8) :
    fictionet_proto_domain_names.dec_octet s = ok (DomainNames.decOctet s.val) := by
  unfold fictionet_proto_domain_names.dec_octet
  rw [DomainNameSyntaxFacts.decOctet_decimal]
  by_cases h3 : s.val.length ≤ 3
  · have hn : ¬ Slice.len s > 3#usize := by scalar_tac
    simp only [hn, ↓reduceIte, h3, decide_true, Bool.true_and]
    by_cases h1 : s.val.length ≤ 1
    · have hm : ¬ Slice.len s > 1#usize := by scalar_tac
      simp only [hm, ↓reduceIte, h1, decide_true, Bool.true_or, Bool.true_and,
        decimal_label_spec]
    · have hm : Slice.len s > 1#usize := by scalar_tac
      have hi : 0 < s.val.length := by omega
      have hx : Slice.index_usize s 0#usize = ok s.val[0] := by
        have hs := Slice.index_usize_spec s 0#usize (by scalar_tac)
        cases he : Slice.index_usize s 0#usize <;> simp_all
      have hhead : s.val.head? = some s.val[0] := List.head?_eq_getElem?.trans
        (List.getElem?_eq_getElem hi)
      simp only [hm, ↓reduceIte, hx, bind_ok, h1, decide_false, Bool.false_or, hhead]
      by_cases hz : s.val[0] = 48#u8
      · have hb : (some s.val[0] != some (Wire.byte 48)) = false := by
          rw [hz]; rfl
        rw [ite_eq_left hz, hb, Bool.false_and]
      · have hb : (some s.val[0] != some (Wire.byte 48)) = true := by
          simp only [bne_iff_ne, ne_eq, Option.some.injEq]
          intro he
          exact hz he
        simp only [hz, ↓reduceIte, hb, Bool.true_and, decimal_label_spec]
  · have hn : Slice.len s > 3#usize := by scalar_tac
    simp only [hn, ↓reduceIte, h3, decide_false, Bool.false_and]

/-- The SNI exclusion's part: a decimal spelling of at most 255. -/
theorem quad_address_spec (s : Slice U8) :
    fictionet_proto_domain_names.quad_part s .Address = ok (DomainNameSyntaxFacts.decimalLabel s.val) := by
  simp only [fictionet_proto_domain_names.quad_part, decimal_label_spec]

/-- The URI part: a dec-octet. -/
theorem quad_uri_spec (s : Slice U8) :
    fictionet_proto_domain_names.quad_part s .UriOctet = ok (DomainNames.decOctet s.val) := by
  simp only [fictionet_proto_domain_names.quad_part, dec_octet_spec]

theorem dotted_quad_loop_body_spec (s : Slice U8) (quad : fictionet_proto_domain_names.Quad)
    (part : Wire.Bytes → Bool)
    (hquad : ∀ t : Slice U8, fictionet_proto_domain_names.quad_part t quad = ok (part t.val))
    (start groups : Usize) (hstart : start.val ≤ s.val.length) :
    ∃ last, last.val = start.val +
        ((s.val.drop start.val).takeWhile (fun b => b.val != 46)).length ∧
      fictionet_proto_domain_names.dotted_quad_loop.body s quad start groups =
        if part
            ((s.val.drop start.val).takeWhile (fun b => b.val != 46)) then
          if last = Slice.len s then ok (done (decide (groups = 3#usize)))
          else if groups = 3#usize then ok (done false)
          else do let n ← groups + 1#usize
                  let j ← last + 1#usize
                  ok (cont (j, n))
        else ok (done false) := by
  obtain ⟨last, hl, hlv0⟩ := boundary_spec s start 46#u8
  have hlv : last.val = start.val +
      ((s.val.drop start.val).takeWhile (fun b => b.val != 46)).length := by simpa using hlv0
  have hlen := (List.takeWhile_prefix (fun b : U8 => b.val != 46)
    (l := s.val.drop start.val)).length_le
  have hr : start.val ≤ last.val ∧ last.val ≤ s.val.length := by
    simp only [List.length_drop] at hlen
    omega
  have hs := core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    (α := U8) { start, «end» := last } s (by scalar_tac) (by scalar_tac)
  obtain ⟨part, hp, hpv⟩ : ∃ part,
      core.slice.index.SliceIndexRangeUsizeSlice.index { start, «end» := last } s = ok part ∧
      part.val = (s.val.drop start.val).take (last.val - start.val) := by
    cases he : core.slice.index.SliceIndexRangeUsizeSlice.index { start, «end» := last } s <;> simp_all
    simp only [List.slice, Nat.add_sub_cancel_left]
  have hpart : part.val = (s.val.drop start.val).takeWhile (fun b => b.val != 46) := by
    rw [hpv, show last.val - start.val =
      ((s.val.drop start.val).takeWhile (fun b => b.val != 46)).length by omega]
    exact (List.prefix_iff_eq_take.mp (List.takeWhile_prefix _)).symm
  refine ⟨last, hlv, ?_⟩
  simp only [fictionet_proto_domain_names.dotted_quad_loop.body, hl, bind_ok,
    Slice.index_SliceIndexRangeUsizeSliceInst, hp, hquad, hpart]

theorem dotted_quad_loop_spec (s : Slice U8) (quad : fictionet_proto_domain_names.Quad)
    (part : Wire.Bytes → Bool)
    (hquad : ∀ t : Slice U8, fictionet_proto_domain_names.quad_part t quad = ok (part t.val))
    (start groups : Usize) (hstart : start.val ≤ s.val.length) (hgroups : groups.val ≤ 3) :
    fictionet_proto_domain_names.dotted_quad_loop s quad start groups =
      ok (decide ((DomainNames.labels (s.val.drop start.val)).length + groups.val = 4) &&
        (DomainNames.labels (s.val.drop start.val)).all part) := by
  generalize hk : s.val.length - start.val = k
  induction k using Nat.strong_induction_on generalizing start groups with
  | _ k ih =>
    obtain ⟨last, hlv, hb⟩ := dotted_quad_loop_body_spec s quad part hquad start groups hstart
    have hlen := (List.takeWhile_prefix (fun b : U8 => b.val != 46)
      (l := s.val.drop start.val)).length_le
    have hr : start.val ≤ last.val ∧ last.val ≤ s.val.length := by
      simp only [List.length_drop] at hlen
      omega
    rw [fictionet_proto_domain_names.dotted_quad_loop, loop]
    simp only []
    rw [hb, DomainNameSyntaxFacts.labels_split]
    by_cases he : last = Slice.len s
    · have heq : last.val = s.val.length := by scalar_tac
      have hp : (s.val.drop start.val).takeWhile (fun b => b.val != 46) = s.val.drop start.val := by
        apply (List.takeWhile_prefix _).eq_of_length
        simp only [List.length_drop]
        omega
      simp only [he, ↓reduceIte, hp]
      by_cases hd : part (s.val.drop start.val) = true <;>
        simp [hd]
      scalar_tac
    · have hlast : last.val < s.val.length := by
        have hn : last.val ≠ s.val.length := by
          intro heq
          exact he (UScalar.eq_of_val_eq (by scalar_tac))
        omega
      have hn : ((s.val.drop start.val).takeWhile (fun b => b.val != 46)).length <
          (s.val.drop start.val).length := by simp only [List.length_drop]; omega
      simp only [he, hn, ↓reduceIte, List.length_cons, List.all_cons]
      by_cases hd : part
          ((s.val.drop start.val).takeWhile (fun b => b.val != 46)) = true
      · simp only [hd, ↓reduceIte, Bool.true_and]
        by_cases hg : groups = 3#usize
        · have hgval : groups.val = 3 := by scalar_tac
          have hnz := DomainNameSyntaxFacts.labels_nonempty
            ((s.val.drop start.val).drop (((s.val.drop start.val).takeWhile (fun b => b.val != 46)).length + 1))
          have hcount : ¬ (DomainNames.labels
              ((s.val.drop start.val).drop (((s.val.drop start.val).takeWhile (fun b => b.val != 46)).length + 1))).length + 1 + groups.val = 4 := by
            have hp : 0 < (DomainNames.labels
                ((s.val.drop start.val).drop (((s.val.drop start.val).takeWhile (fun b => b.val != 46)).length + 1))).length :=
              List.length_pos_iff.mpr hnz
            omega
          subst groups
          simp only [↓reduceIte, bind_ok, decide_eq_false hcount, Bool.false_and]
        · simp only [hg, ↓reduceIte]
          have hgval : groups.val < 3 := by
            have hh : groups.val ≠ 3 := by
              intro hv
              exact hg (UScalar.eq_of_val_eq (by scalar_tac))
            omega
          obtain ⟨n, hn, hnv⟩ : ∃ n, groups + 1#usize = ok n ∧ n.val = groups.val + 1 := by
            have hs := Usize.add_spec (x := groups) (y := 1#usize) (by scalar_tac)
            cases hh : groups + 1#usize <;> simp_all
          obtain ⟨j, hj, hjv⟩ : ∃ j, last + 1#usize = ok j ∧ j.val = last.val + 1 := by
            have hs := Usize.add_spec (x := last) (y := 1#usize) (by scalar_tac)
            cases hh : last + 1#usize <;> simp_all
          simp only [hn, hj, bind_ok]
          rw [← fictionet_proto_domain_names.dotted_quad_loop,
            ih (s.val.length - j.val) (by omega) j n (by omega) (by omega) rfl]
          have hdrop : (s.val.drop start.val).drop
              (((s.val.drop start.val).takeWhile (fun b => b.val != 46)).length + 1) = s.val.drop j.val := by
            rw [List.drop_drop]
            congr 1
            omega
          rw [hdrop, hnv]
          simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      · have hf := Bool.eq_false_iff.mpr hd
        simp only [hf, Bool.false_eq_true, ↓reduceIte, bind_ok, Bool.false_and, Bool.and_false]

theorem dotted_quad_spec (quad : fictionet_proto_domain_names.Quad) (part : Wire.Bytes → Bool)
    (hquad : ∀ t : Slice U8, fictionet_proto_domain_names.quad_part t quad = ok (part t.val))
    (s : Slice U8) :
    fictionet_proto_domain_names.dotted_quad s quad = ok ((DomainNames.labels s.val).length == 4 &&
      (DomainNames.labels s.val).all part) := by
  rw [fictionet_proto_domain_names.dotted_quad, dotted_quad_loop_spec s quad part hquad 0#usize 0#usize (by simp) (by decide)]
  simp only [UScalar.ofNatCore_val_eq, List.drop_zero, Nat.add_zero]
  have hc : decide ((DomainNames.labels s.val).length = 4) =
      ((DomainNames.labels s.val).length == 4) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, beq_iff_eq]
  rw [hc]

theorem sni_host_name_spec (s : Slice U8) :
    fictionet_proto_domain_names.sni_host_name s = ok (DomainNames.sniHostName s.val) := by
  simp only [fictionet_proto_domain_names.sni_host_name, host_name_spec,
    dotted_quad_spec .Address _ quad_address_spec, bind_ok,
    DomainNames.sniHostName, ← DomainNameSyntaxFacts.quad_dotted]
  split <;> simp_all

#print axioms sni_host_name_spec

end DomainNameSyntax
