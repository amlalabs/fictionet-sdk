module

public import DomainNamesProofs.Effect.Base
import all FictionetProtoDomainNames.Groups.absolute_host_name
import all FictionetProtoDomainNames.Groups.alnum
import all FictionetProtoDomainNames.Groups.boundary_loop_body
import all FictionetProtoDomainNames.Groups.dec_octet
import all FictionetProtoDomainNames.Groups.decimal_label_loop_body
import all FictionetProtoDomainNames.Groups.digit
import all FictionetProtoDomainNames.Groups.host_label
import all FictionetProtoDomainNames.Groups.host_name
import all FictionetProtoDomainNames.Groups.label_characters_loop_body
import all FictionetProtoDomainNames.Groups.letter
import all FictionetProtoDomainNames.Groups.preferred_label
import all FictionetProtoDomainNames.Groups.preferred_name
import all FictionetProtoDomainNames.Groups.root_dot_start
import all FictionetProtoDomainNames.Groups.text_label
import all FictionetProtoDomainNames.Groups.text_name_loop_body

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_proto_domain_names

namespace DomainNamesProofs.Effect

set_option backward.isDefEq.respectTransparency false

/-! ## Pure character, label, split, and decimal helpers -/

def isLetter (b : U8) : Bool :=
  (65 ≤ b.val && b.val ≤ 90) || (97 ≤ b.val && b.val ≤ 122)

def isDigit (b : U8) : Bool :=
  48 ≤ b.val && b.val ≤ 57

def isAlnum (b : U8) : Bool :=
  isLetter b || isDigit b

def isHostLabel (l : List U8) : Bool :=
  labelOk l &&
  l.head?.any isAlnum &&
  l.getLast?.any isAlnum &&
  l.all (fun b => isAlnum b || b.val == 45)

def isPreferredLabel (l : List U8) : Bool :=
  isHostLabel l && l.head?.any isLetter

def isTextLabel (preferred : Bool) (l : List U8) : Bool :=
  if preferred then isPreferredLabel l else isHostLabel l

def splitByte (sep : U8) : List U8 → List (List U8)
  | [] => [[]]
  | b :: rest =>
    if b.val == sep.val then [] :: splitByte sep rest
    else
      match splitByte sep rest with
      | [] => [[b]]
      | first :: others => (b :: first) :: others

theorem splitByte_nonempty (sep : U8) (s : List U8) : splitByte sep s ≠ [] := by
  induction s with
  | nil => simp [splitByte]
  | cons b rest ih =>
    unfold splitByte
    split
    · simp
    · cases splitByte sep rest <;> simp

theorem splitByte_step (sep : U8) (s : List U8) :
    splitByte sep s =
      let prefix_ := s.takeWhile (fun b => b.val != sep.val)
      if prefix_.length < s.length then
        prefix_ :: splitByte sep (s.drop (prefix_.length + 1))
      else [prefix_] := by
  induction s with
  | nil => simp [splitByte]
  | cons b rest ih =>
    by_cases he : b.val = sep.val
    · have hb : (b.val == sep.val) = true := by simp [he]
      have hne : (b.val != sep.val) = false := by simp [he]
      simp [splitByte, hb, hne]
    · have hb : (b.val == sep.val) = false := by simp [he]
      have hne : (b.val != sep.val) = true := by simp [he]
      simp only [splitByte, hb, Bool.false_eq_true, ↓reduceIte, List.takeWhile_cons, hne,
        List.length_cons, Nat.add_lt_add_iff_right, List.drop_succ_cons]
      rw [ih]
      by_cases hlt : (List.takeWhile (fun b => b.val != sep.val) rest).length < rest.length <;>
        simp [hlt]

def isTextName (preferred : Bool) (s : List U8) : Bool :=
  decide (s.length ≤ 253) && (splitByte 46#u8 s).all (isTextLabel preferred)

def isHostName (s : List U8) : Bool :=
  isTextName false s

def isPreferredName (s : List U8) : Bool :=
  (s == [32#u8]) || isTextName true s

def stripRootDot (s : List U8) : List U8 :=
  if s.getLast? == some 46#u8 then s.dropLast else s

def isDecimalLabel (s : List U8) : Bool :=
  !s.isEmpty && s.all isDigit &&
    decide (s.foldl (fun acc b => acc * 10 + (b.val - 48)) 0 ≤ 255)

def isDecOctet (s : List U8) : Bool :=
  decide (s.length ≤ 3) &&
    (decide (s.length ≤ 1) || (s.head? != some 48#u8)) &&
    isDecimalLabel s

theorem decimal_fold_growth (s : List U8) (acc : Nat) :
    acc ≤ s.foldl (fun a b => a * 10 + (b.val - 48)) acc := by
  induction s generalizing acc with
  | nil => exact Nat.le_refl _
  | cons b rest ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (by omega) (ih _)

/-! ## Effect lemmas -/

theorem letter_effect (b : U8) :
    fictionet_proto_domain_names.letter b = ok (isLetter b) := by
  unfold fictionet_proto_domain_names.letter
  repeat' split
  all_goals congr 1
  all_goals apply Bool.eq_iff_iff.mpr
  all_goals simp only [isLetter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  all_goals scalar_tac

theorem digit_effect (b : U8) :
    fictionet_proto_domain_names.digit b = ok (isDigit b) := by
  unfold fictionet_proto_domain_names.digit
  split
  all_goals congr 1
  all_goals apply Bool.eq_iff_iff.mpr
  all_goals simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq]
  all_goals scalar_tac

theorem alnum_effect (b : U8) :
    fictionet_proto_domain_names.alnum b = ok (isAlnum b) := by
  simp only [fictionet_proto_domain_names.alnum, letter_effect, digit_effect, bind_ok, isAlnum]

theorem label_characters_loop_body_effect (s : Slice U8) (i : Usize) :
    fictionet_proto_domain_names.label_characters_loop.body s i =
      if h : i.val < s.val.length then
        if isAlnum s.val[i.val] || (s.val[i.val].val == 45) then
          do let j ← i + 1#usize; ok (cont j)
        else ok (done false)
      else ok (done true) := by
  unfold fictionet_proto_domain_names.label_characters_loop.body
  by_cases h : i.val < s.val.length
  · have hi : i < Slice.len s := by scalar_tac
    have heq : decide (s.val[i.val] = 45#u8) = (s.val[i.val].val == 45) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, beq_iff_eq]
      scalar_tac
    simp only [hi, h, ↓reduceIte, ↓reduceDIte, index_at s i h, bind_ok, alnum_effect, heq]
  · have hi : ¬ i < Slice.len s := by scalar_tac
    simp only [hi, h, ↓reduceIte, ↓reduceDIte]

theorem label_characters_loop_effect (s : Slice U8) (i : Usize) (hi : i.val ≤ s.val.length) :
    fictionet_proto_domain_names.label_characters_loop s i =
      ok ((s.val.drop i.val).all (fun b => isAlnum b || (b.val == 45))) := by
  generalize hk : s.val.length - i.val = k
  induction k using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    rw [fictionet_proto_domain_names.label_characters_loop, loop, label_characters_loop_body_effect]
    by_cases h : i.val < s.val.length
    · simp only [h, ↓reduceDIte]
      rw [List.drop_eq_getElem_cons h]
      by_cases hv : (isAlnum s.val[i.val] || (s.val[i.val].val == 45)) = true
      · simp only [hv, ↓reduceIte, List.all_cons, Bool.true_and]
        obtain ⟨j, hj, hjv⟩ := add_one i (by scalar_tac)
        simp only [hj, bind_ok]
        rw [← fictionet_proto_domain_names.label_characters_loop,
          ih (s.val.length - j.val) (by omega) j (by omega) rfl, hjv]
      · have hf := Bool.eq_false_iff.mpr hv
        simp only [hf, Bool.false_eq_true, ↓reduceIte, bind_ok, List.all_cons, Bool.false_and]
    · have hz : i.val = s.val.length := by omega
      simp [hz]

theorem label_characters_effect (s : Slice U8) :
    fictionet_proto_domain_names.label_characters s =
      ok (s.val.all (fun b => isAlnum b || (b.val == 45))) := by
  simpa [fictionet_proto_domain_names.label_characters] using
    label_characters_loop_effect s 0#usize (by simp)

theorem host_label_effect (s : Slice U8) :
    fictionet_proto_domain_names.host_label s = ok (isHostLabel s.val) := by
  rw [fictionet_proto_domain_names.host_label, label_valid_effect]
  by_cases hv : labelOk s.val = true
  · have hlen : 1 ≤ s.val.length ∧ s.val.length ≤ 63 := by
      simpa [labelOk] using hv
    have hx := index_at s 0#usize (by scalar_tac)
    obtain ⟨last, hl, hlv⟩ := sub_ok (Slice.len s) 1#usize (by scalar_tac)
    have hlv' : last.val = s.val.length - 1 := by simpa [Slice.len_val] using hlv
    have hy := index_at s last (by omega)
    simp only [hv, ↓reduceIte, bind_ok, hx, hy, hl, alnum_effect, label_characters_effect,
      isHostLabel, Bool.true_and, List.head?_eq_getElem?, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega : 0 < s.val.length),
      List.getElem?_eq_getElem (by omega : s.val.length - 1 < s.val.length), Option.any_some, hlv']
    by_cases ha : isAlnum s.val[0] = true <;>
      by_cases hb : isAlnum s.val[s.val.length - 1] = true <;> simp_all
  · have hf := Bool.eq_false_iff.mpr hv
    simp only [hf, Bool.false_eq_true, ↓reduceIte, bind_ok, isHostLabel, Bool.false_and]

theorem preferred_label_effect (s : Slice U8) :
    fictionet_proto_domain_names.preferred_label s = ok (isPreferredLabel s.val) := by
  rw [fictionet_proto_domain_names.preferred_label, host_label_effect]
  by_cases hv : isHostLabel s.val = true
  · have hlen : 0 < s.val.length := by
      simp [isHostLabel, labelOk] at hv
      omega
    have hx := index_at s 0#usize (by scalar_tac)
    simp only [hv, ↓reduceIte, bind_ok, hx, letter_effect, isPreferredLabel,
      Bool.true_and, List.head?_eq_getElem?, List.getElem?_eq_getElem hlen, Option.any_some]
    rfl
  · have hf := Bool.eq_false_iff.mpr hv
    simp only [hf, Bool.false_eq_true, ↓reduceIte, bind_ok, isPreferredLabel, Bool.false_and]

theorem boundary_loop_body_effect (s : Slice U8) (separator : U8) (i : Usize) :
    fictionet_proto_domain_names.boundary_loop.body s separator i =
      if h : i.val < s.val.length then
        if s.val[i.val] = separator then ok (done i)
        else do let j ← i + 1#usize; ok (cont j)
      else ok (done i) := by
  unfold fictionet_proto_domain_names.boundary_loop.body
  by_cases h : i.val < s.val.length
  · have hi : i < Slice.len s := by scalar_tac
    simp only [hi, h, ↓reduceIte, ↓reduceDIte, index_at s i h, bind_ok]
  · have hi : ¬ i < Slice.len s := by scalar_tac
    simp only [hi, h, ↓reduceIte, ↓reduceDIte]

theorem boundary_loop_effect (s : Slice U8) (separator : U8) (i : Usize) :
    ∃ last, fictionet_proto_domain_names.boundary_loop s separator i = ok last ∧
      last.val = i.val + ((s.val.drop i.val).takeWhile (fun b => b.val != separator.val)).length := by
  generalize hk : s.val.length - i.val = k
  induction k using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    rw [fictionet_proto_domain_names.boundary_loop, loop, boundary_loop_body_effect]
    by_cases h : i.val < s.val.length
    · simp only [h, ↓reduceDIte]
      by_cases he : s.val[i.val] = separator
      · refine ⟨i, by simp only [he, ↓reduceIte, bind_ok], ?_⟩
        have hv : s.val[i.val].val = separator.val := congrArg UScalar.val he
        rw [List.drop_eq_getElem_cons h]
        simp only [List.takeWhile_cons, hv, bne_self_eq_false, Bool.false_eq_true,
          ↓reduceIte, List.length_nil, Nat.add_zero]
      · simp only [he, ↓reduceIte]
        have hv : s.val[i.val].val ≠ separator.val := fun hh => he (UScalar.eq_of_val_eq hh)
        obtain ⟨j, hj, hjv⟩ := add_one i (by scalar_tac)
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

/-- Outcome of `boundary` finding the next separator byte from `start`. -/
structure BoundaryOutcome (s : Slice U8) (start : Usize) (sep : U8) where
  last : Usize
  call : fictionet_proto_domain_names.boundary s start sep = ok last
  lastVal : last.val = start.val + ((s.val.drop start.val).takeWhile (fun b => b.val != sep.val)).length
  geStart : start.val ≤ last.val
  leLen : last.val ≤ s.val.length
  sliceEq : (s.val.drop start.val).take (last.val - start.val) =
    (s.val.drop start.val).takeWhile (fun b => b.val != sep.val)

theorem boundary_effect (s : Slice U8) (start : Usize) (sep : U8)
    (hstart : start.val ≤ s.val.length) :
    Nonempty (BoundaryOutcome s start sep) := by
  obtain ⟨last, hl, hlv⟩ := boundary_loop_effect s sep start
  have hlen := (List.takeWhile_prefix (fun b : U8 => b.val != sep.val) (l := s.val.drop start.val)).length_le
  simp only [List.length_drop] at hlen
  refine ⟨{
    last := last
    call := hl
    lastVal := hlv
    geStart := by omega
    leLen := by omega
    sliceEq := ?_
  }⟩
  rw [show last.val - start.val =
    ((s.val.drop start.val).takeWhile (fun b => b.val != sep.val)).length by omega]
  exact (List.prefix_iff_eq_take.mp (List.takeWhile_prefix _)).symm

theorem text_label_effect (s : Slice U8) (first last : Usize) (preferred : Bool)
    (hstart : first.val ≤ last.val) (hend : last.val ≤ s.val.length) :
    fictionet_proto_domain_names.text_label s first last preferred =
      ok (isTextLabel preferred ((s.val.drop first.val).take (last.val - first.val))) := by
  obtain ⟨part, hp, hpv⟩ := range_index s first last hstart hend
  cases preferred <;> simp only [fictionet_proto_domain_names.text_label, Bool.false_eq_true, ↓reduceIte,
    Slice.index_SliceIndexRangeUsizeSliceInst, hp, bind_ok, host_label_effect,
    preferred_label_effect, hpv, isTextLabel]

theorem text_name_loop_body_effect (s : Slice U8) (preferred : Bool) (start : Usize)
    (hstart : start.val ≤ s.val.length) :
    ∃ last, last.val = start.val + ((s.val.drop start.val).takeWhile (fun b => b.val != 46)).length ∧
      fictionet_proto_domain_names.text_name_loop.body s preferred start =
        if isTextLabel preferred ((s.val.drop start.val).takeWhile (fun b => b.val != 46)) then
          if last = Slice.len s then ok (done true)
          else do let j ← last + 1#usize; ok (cont j)
        else ok (done false) := by
  obtain ⟨b⟩ := boundary_effect s start 46#u8 hstart
  refine ⟨b.last, by simpa using b.lastVal, ?_⟩
  simp only [fictionet_proto_domain_names.text_name_loop.body, b.call, bind_ok,
    text_label_effect s start b.last preferred b.geStart b.leLen, b.sliceEq]
  rfl

theorem text_name_loop_effect (s : Slice U8) (preferred : Bool) (start : Usize)
    (hstart : start.val ≤ s.val.length) :
    fictionet_proto_domain_names.text_name_loop s preferred start =
      ok ((splitByte 46#u8 (s.val.drop start.val)).all (isTextLabel preferred)) := by
  generalize hk : s.val.length - start.val = k
  induction k using Nat.strong_induction_on generalizing start with
  | _ k ih =>
    obtain ⟨last, hlv, hb⟩ := text_name_loop_body_effect s preferred start hstart
    have hlen := (List.takeWhile_prefix (fun b : U8 => b.val != 46)
      (l := s.val.drop start.val)).length_le
    have hr : start.val ≤ last.val ∧ last.val ≤ s.val.length := by
      simp only [List.length_drop] at hlen; omega
    rw [fictionet_proto_domain_names.text_name_loop, loop, hb, splitByte_step]
    simp only [show (46#u8).val = 46 from rfl]
    by_cases he : last = Slice.len s
    · have heq : last.val = s.val.length := by scalar_tac
      have hp : (s.val.drop start.val).takeWhile (fun b => b.val != 46) = s.val.drop start.val := by
        apply (List.takeWhile_prefix _).eq_of_length
        simp only [List.length_drop]; omega
      simp only [he, ↓reduceIte, hp]
      split <;> simp_all
    · have hlast : last.val < s.val.length := by
        have hn : last.val ≠ s.val.length := fun heq => he (UScalar.eq_of_val_eq (by scalar_tac))
        omega
      have hn : ((s.val.drop start.val).takeWhile (fun b => b.val != 46)).length <
          (s.val.drop start.val).length := by simp only [List.length_drop]; omega
      simp only [he, hn, ↓reduceIte, List.all_cons]
      by_cases hv : isTextLabel preferred
          ((s.val.drop start.val).takeWhile (fun b => b.val != 46)) = true
      · simp only [hv, ↓reduceIte, Bool.true_and]
        obtain ⟨j, hj, hjv⟩ := add_one last (by scalar_tac)
        simp only [hj, bind_ok]
        rw [← fictionet_proto_domain_names.text_name_loop,
          ih (s.val.length - j.val) (by omega) j (by omega) rfl]
        have hd : (s.val.drop start.val).drop
            (((s.val.drop start.val).takeWhile (fun b => b.val != 46)).length + 1) = s.val.drop j.val := by
          rw [List.drop_drop]; congr 1; omega
        rw [hd]
      · have hf := Bool.eq_false_iff.mpr hv
        simp only [hf, Bool.false_eq_true, ↓reduceIte, bind_ok, Bool.false_and]

theorem text_name_effect (s : Slice U8) (preferred : Bool) :
    fictionet_proto_domain_names.text_name s preferred = ok (isTextName preferred s.val) := by
  unfold fictionet_proto_domain_names.text_name isTextName
  by_cases h : s.val.length ≤ 253
  · have hn : ¬ Slice.len s > 253#usize := by scalar_tac
    simp only [hn, ↓reduceIte, h, decide_true, Bool.true_and]
    simpa using text_name_loop_effect s preferred 0#usize (by simp)
  · have hn : Slice.len s > 253#usize := by scalar_tac
    simp only [hn, ↓reduceIte, h, decide_false, Bool.false_and]

theorem host_name_effect (s : Slice U8) :
    fictionet_proto_domain_names.host_name s = ok (isHostName s.val) := by
  rw [fictionet_proto_domain_names.host_name, text_name_effect]; rfl

theorem preferred_name_effect (s : Slice U8) :
    fictionet_proto_domain_names.preferred_name s = ok (isPreferredName s.val) := by
  rw [fictionet_proto_domain_names.preferred_name, isPreferredName]
  by_cases hlen : s.val.length = 1
  · have hl : Slice.len s = 1#usize := by scalar_tac
    have hx := index_at s 0#usize (by scalar_tac)
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hlen
    simp only [hl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hx, bind_ok,
      text_name_effect, hb, List.cons_beq_cons, beq_self_eq_true, Bool.and_true]
    by_cases he : b = 32#u8 <;> simp [he]
  · have hl : Slice.len s ≠ 1#usize := by scalar_tac
    have hn : s.val ≠ [32#u8] := by
      intro hh
      have h := congrArg List.length hh
      simp only [List.length_cons, List.length_nil] at h
      exact hlen h
    simp [hl, text_name_effect, hn]

theorem root_dot_start_effect (s : Slice U8) :
    ∃ i, fictionet_proto_domain_names.root_dot_start s = ok i ∧ i.val ≤ s.val.length ∧
      s.val.take i.val = stripRootDot s.val := by
  unfold fictionet_proto_domain_names.root_dot_start stripRootDot
  simp only [core.slice.Slice.is_empty, bind_ok, Slice.length]
  by_cases hlen : s.val.length = 0
  · have he : s.val = [] := List.length_eq_zero_iff.mp hlen
    refine ⟨0#usize, by simp [hlen], by simp, by simp [he]⟩
  · simp only [hlen, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨last, hl, hlv⟩ := sub_ok (Slice.len s) 1#usize (by scalar_tac)
    have hlv' : last.val = s.val.length - 1 := by simpa [Slice.len_val] using hlv
    have hx := index_at s last (by omega)
    have hget : s.val.getLast? = some s.val[last.val] := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      simp only [hlv']
    simp only [hl, hx, bind_ok]
    by_cases hb : s.val[last.val] = 46#u8
    · refine ⟨last, by simp only [hb, ↓reduceIte], by omega, ?_⟩
      rw [hget, hb]
      simp only [beq_self_eq_true, ↓reduceIte, List.dropLast_eq_take, hlv']
    · refine ⟨Slice.len s, by simp only [hb, ↓reduceIte], by scalar_tac, ?_⟩
      have hne : (some s.val[last.val] == some 46#u8) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
        exact hb
      simp only [hget, hne, Bool.false_eq_true, ↓reduceIte, Slice.len_val, List.take_length]

theorem absolute_host_name_effect (s : Slice U8) :
    fictionet_proto_domain_names.absolute_host_name s = ok (isHostName (stripRootDot s.val)) := by
  obtain ⟨i, hi, hle, htake⟩ := root_dot_start_effect s
  obtain ⟨part, hp, hpv⟩ := to_index s i hle
  simp only [fictionet_proto_domain_names.absolute_host_name, hi, bind_ok,
    Slice.index_SliceIndexRangeToUsizeSliceInst, hp, host_name_effect, hpv, htake]

theorem from_u8_u16 (x : U8) : core.convert.num.FromU16U8.from x = UScalar.cast .U16 x := rfl

theorem decimal_label_loop_body_effect (s : Slice U8) (value : U16) (i : Usize) :
    fictionet_proto_domain_names.decimal_label_loop.body s value i =
      if h : i.val < s.val.length then
        if isDigit s.val[i.val] then do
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
    simp only [hi, h, ↓reduceIte, ↓reduceDIte, index_at s i h, bind_ok, digit_effect, lift, from_u8_u16]
  · have hi : ¬ i < Slice.len s := by scalar_tac
    simp only [hi, h, ↓reduceIte, ↓reduceDIte]

theorem decimal_label_loop_effect (s : Slice U8) (value : U16) (i : Usize)
    (hvalue : value.val ≤ 255) (hi : i.val ≤ s.val.length) :
    fictionet_proto_domain_names.decimal_label_loop s value i = ok ((s.val.drop i.val).all isDigit &&
      decide ((s.val.drop i.val).foldl (fun acc b => acc * 10 + (b.val - 48)) value.val ≤ 255)) := by
  generalize hk : s.val.length - i.val = k
  induction k using Nat.strong_induction_on generalizing i value with
  | _ k ih =>
    rw [fictionet_proto_domain_names.decimal_label_loop, loop]
    simp only []
    rw [decimal_label_loop_body_effect]
    by_cases h : i.val < s.val.length
    · simp only [h, ↓reduceDIte]
      rw [List.drop_eq_getElem_cons h]
      by_cases hd : isDigit s.val[i.val] = true
      · have hdb : 48 ≤ s.val[i.val].val ∧ s.val[i.val].val ≤ 57 := by
          simpa [isDigit] using hd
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
          obtain ⟨j, hj, hjv⟩ := add_one i (by scalar_tac)
          simp only [hj, bind_ok]
          rw [← fictionet_proto_domain_names.decimal_label_loop,
            ih (s.val.length - j.val) (by omega) n j hnv' (by omega) rfl, hjv, hnv]
        · have hcmp : n > 255#u16 := by scalar_tac
          have hg := decimal_fold_growth (s.val.drop (i.val + 1)) n.val
          have hfalse : ¬ (s.val.drop (i.val + 1)).foldl
              (fun acc b => acc * 10 + (b.val - 48))
              (value.val * 10 + (s.val[i.val].val - 48)) ≤ 255 := by
            rw [← hnv]; intro hle; exact hnv' (Nat.le_trans hg hle)
          simp only [hcmp, ↓reduceIte, bind_ok, decide_eq_false hfalse, Bool.and_false]
      · have hf := Bool.eq_false_iff.mpr hd
        simp only [hf, Bool.false_eq_true, ↓reduceIte, bind_ok, List.all_cons, Bool.false_and]
    · have hz : i.val = s.val.length := by omega
      simp [hz, hvalue]

theorem decimal_label_effect (s : Slice U8) :
    fictionet_proto_domain_names.decimal_label s = ok (isDecimalLabel s.val) := by
  unfold fictionet_proto_domain_names.decimal_label isDecimalLabel
  simp only [core.slice.Slice.is_empty, bind_ok, Slice.length]
  by_cases h : s.val.length = 0
  · have he : s.val = [] := List.length_eq_zero_iff.mp h
    simp [he]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [decimal_label_loop_effect s 0#u16 0#usize (by decide) (by simp)]
    have he : s.val.isEmpty = false := by
      cases hv : s.val with
      | nil => simp_all
      | cons _ _ => rfl
    simp [he]

theorem dec_octet_effect (s : Slice U8) :
    fictionet_proto_domain_names.dec_octet s = ok (isDecOctet s.val) := by
  unfold fictionet_proto_domain_names.dec_octet isDecOctet
  by_cases h3 : s.val.length ≤ 3
  · have hn : ¬ Slice.len s > 3#usize := by scalar_tac
    simp only [hn, ↓reduceIte, h3, decide_true, Bool.true_and]
    by_cases h1 : s.val.length ≤ 1
    · have hm : ¬ Slice.len s > 1#usize := by scalar_tac
      simp only [hm, ↓reduceIte, h1, decide_true, Bool.true_or, Bool.true_and, decimal_label_effect]
    · have hm : Slice.len s > 1#usize := by scalar_tac
      have hi : 0 < s.val.length := by omega
      have hx := index_at s 0#usize (by scalar_tac)
      have h0 : (0#usize).val = 0 := rfl
      simp only [h0] at hx
      have hhead : s.val.head? = some s.val[0] :=
        List.head?_eq_getElem?.trans (List.getElem?_eq_getElem hi)
      simp only [hm, ↓reduceIte, hx, bind_ok, h1, decide_false, Bool.false_or, hhead]
      by_cases hz : s.val[0] = 48#u8
      · simp only [hz, ↓reduceIte, bne_self_eq_false, Bool.false_and]
      · have hb : (some s.val[0] != some 48#u8) = true := by
          simp only [bne_iff_ne, ne_eq, Option.some.injEq]; exact hz
        simp only [hz, ↓reduceIte, hb, Bool.true_and, decimal_label_effect]
  · have hn : Slice.len s > 3#usize := by scalar_tac
    simp only [hn, ↓reduceIte, h3, decide_false, Bool.false_and]

end DomainNamesProofs.Effect
