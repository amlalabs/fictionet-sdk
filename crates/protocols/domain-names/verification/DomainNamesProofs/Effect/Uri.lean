module

public import DomainNamesProofs.Effect.SyntaxBase
import all FictionetProtoDomainNames.Groups.hex
import all FictionetProtoDomainNames.Groups.hex_value
import all FictionetProtoDomainNames.Groups.reg_name_character
import all FictionetProtoDomainNames.Groups.reg_name_loop_body
import all FictionetProtoDomainNames.Groups.same_reg_name

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_proto_domain_names

namespace DomainNamesProofs.Effect

set_option backward.isDefEq.respectTransparency false

/-! ## Pure URI character and registered-name evaluators -/

def isHex (b : U8) : Bool :=
  isDigit b || (97 ≤ (foldByte b).val && (foldByte b).val ≤ 102)

def hexVal (b : U8) : Nat :=
  if isDigit b then b.val - 48 else (foldByte b).val - 87

def isRegNameChar (b : U8) : Bool :=
  isAlnum b ||
    ([45#u8, 46#u8, 95#u8, 126#u8, 33#u8, 36#u8, 38#u8, 39#u8, 40#u8, 41#u8,
      42#u8, 43#u8, 44#u8, 59#u8, 61#u8].contains b)

def isRegName : List U8 → Bool
  | [] => true
  | b :: rest =>
    if b.val == 37 then
      match rest with
      | hi :: lo :: tail => isHex hi && isHex lo && isRegName tail
      | _ => false
    else
      isRegNameChar b && isRegName rest

theorem isRegName_at (s : List U8) (i : Nat) :
    isRegName (s.drop i) =
      if h : i < s.length then
        if s[i].val = 37 then
          if h3 : i + 3 ≤ s.length then
            isHex s[i + 1] && isHex s[i + 2] && isRegName (s.drop (i + 3))
          else false
        else isRegNameChar s[i] && isRegName (s.drop (i + 1))
      else true := by
  by_cases h : i < s.length
  · simp only [h, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons h]
    by_cases hp : s[i].val = 37
    · by_cases h3 : i + 3 ≤ s.length
      · rw [List.drop_eq_getElem_cons (by omega : i + 1 < s.length),
          List.drop_eq_getElem_cons (by omega : i + 2 < s.length)]
        simp only [isRegName, hp, beq_self_eq_true, ↓reduceIte, h3, ↓reduceDIte]
      · simp only [hp, ↓reduceIte, h3, ↓reduceDIte]
        cases hd1 : s.drop (i + 1) with
        | nil => simp [isRegName, hp]
        | cons hi r1 =>
          cases hd2 : r1 with
          | nil => simp [isRegName, hp]
          | cons lo tail =>
            have hl := congrArg List.length hd1
            rw [hd2] at hl
            simp only [List.length_drop, List.length_cons] at hl
            omega
    · have hne : (s[i].val == 37) = false := by simp [hp]
      cases hd1 : s.drop (i + 1) with
      | nil => simp [isRegName, hp, hne]
      | cons hi r1 =>
        cases hd2 : r1 with
        | nil => simp [isRegName, hp, hne]
        | cons lo tail => simp [isRegName, hp, hne]
  · have hd : s.drop i = [] := List.drop_eq_nil_iff.mpr (by omega)
    simp [h, hd, isRegName]

/-! ## Effect lemmas -/

theorem hex_effect (b : U8) :
    fictionet_proto_domain_names.hex b = ok (isHex b) := by
  simp only [fictionet_proto_domain_names.hex, digit_effect, fold_case_effect, bind_ok, isHex]
  split
  · simp_all
  · split
    · rename_i h
      have hv : (foldByte b).val < 97 := by scalar_tac
      simp_all
    · rename_i h
      have hv : 97 ≤ (foldByte b).val := by scalar_tac
      simp only [hv, decide_true, Bool.true_and]
      congr 2
      scalar_tac

theorem hex_value_effect (b : U8) (h : isHex b = true) :
    ∃ v : U8, fictionet_proto_domain_names.hex_value b = ok v ∧ v.val = hexVal b := by
  unfold fictionet_proto_domain_names.hex_value
  rw [digit_effect]
  simp only [bind_ok]
  by_cases hd : isDigit b = true
  · have hdb : 48 ≤ b.val ∧ b.val ≤ 57 := by simpa [isDigit] using hd
    obtain ⟨v, hv, hvv⟩ : ∃ v, b - 48#u8 = ok v ∧ v.val = b.val - 48 := by
      have hs := U8.sub_spec (x := b) (y := 48#u8) (by scalar_tac)
      cases he : b - 48#u8 <;> simp_all
    refine ⟨v, by simp only [hd, ↓reduceIte, hv], by rw [hvv]; simp [hexVal, hd]⟩
  · have hr : 97 ≤ (foldByte b).val ∧ (foldByte b).val ≤ 102 := by
      simp only [isHex, hd, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h
    simp only [fold_case_effect, bind_ok]
    obtain ⟨v, hv, hvv⟩ : ∃ v, foldByte b - 87#u8 = ok v ∧ v.val = (foldByte b).val - 87 := by
      have hs := U8.sub_spec (x := foldByte b) (y := 87#u8) (by scalar_tac)
      cases he : foldByte b - 87#u8 <;> simp_all
    refine ⟨v, by simp only [hd, Bool.false_eq_true, ↓reduceIte, hv], by rw [hvv]; simp [hexVal, hd]⟩

theorem reg_name_character_effect (b : U8) :
    fictionet_proto_domain_names.reg_name_character b = ok (isRegNameChar b) := by
  simp only [fictionet_proto_domain_names.reg_name_character, alnum_effect, bind_ok, isRegNameChar]
  split
  · simp_all
  · rename_i h
    have hlit : ∀ n : Nat, (UScalar.mk (BitVec.ofNat 8 n) : U8).val = n % 256 := fun _ => rfl
    simp only [h, Bool.false_or, List.contains_cons, List.contains_nil, Bool.or_false]
    split <;> (simp_all; try rfl)

theorem reg_name_loop_body_effect (s : Slice U8) (i : Usize) :
    fictionet_proto_domain_names.reg_name_loop.body s i =
      if h : i.val < s.val.length then
        if s.val[i.val].val = 37 then
          if room : i.val + 3 ≤ s.val.length then
            if isHex s.val[i.val + 1] && isHex s.val[i.val + 2] then
              do let j ← i + 3#usize; ok (cont j)
            else ok (done false)
          else ok (done false)
        else if isRegNameChar s.val[i.val] then
          do let j ← i + 1#usize; ok (cont j)
        else ok (done false)
      else ok (done true) := by
  unfold fictionet_proto_domain_names.reg_name_loop.body
  by_cases h : i.val < s.val.length
  · have hi : i < Slice.len s := by scalar_tac
    simp only [h, hi, ↓reduceDIte, ↓reduceIte, index_at s i h, bind_ok]
    by_cases hp : s.val[i.val].val = 37
    · have hp' : s.val[i.val] = 37#u8 := by scalar_tac
      obtain ⟨room, hr, hrv⟩ := sub_ok (Slice.len s) i (by scalar_tac)
      simp only [hp', show (37#u8).val = 37 from rfl, ↓reduceIte, hr, bind_ok]
      by_cases enough : i.val + 3 ≤ s.val.length
      · have hr' : ¬ room < 3#usize := by scalar_tac
        simp only [enough, ↓reduceDIte, hr', ↓reduceIte]
        obtain ⟨j, hj, hjv⟩ := add_one i (by scalar_tac)
        obtain ⟨k, hk, hkv⟩ := add_ok i 2#usize (by scalar_tac)
        have hkv' : k.val = i.val + 2 := by simpa using hkv
        have hy : Slice.index_usize s j = ok s.val[i.val + 1] := by
          rw [index_at s j (by omega)]; simp [hjv]
        have hz : Slice.index_usize s k = ok s.val[i.val + 2] := by
          rw [index_at s k (by omega)]; simp [hkv']
        simp only [hj, hk, hy, hz, hex_effect, bind_ok]
        split <;> simp_all
      · have hr' : room < 3#usize := by scalar_tac
        simp only [enough, ↓reduceDIte, hr', ↓reduceIte]
    · have hp' : s.val[i.val] ≠ 37#u8 := by scalar_tac
      simp only [hp, hp', ↓reduceIte, reg_name_character_effect, bind_ok]
  · have hi : ¬ i < Slice.len s := by scalar_tac
    simp only [h, hi, ↓reduceDIte, ↓reduceIte]

theorem reg_name_loop_effect (s : Slice U8) (i : Usize) (hi : i.val ≤ s.val.length) :
    fictionet_proto_domain_names.reg_name_loop s i = ok (isRegName (s.val.drop i.val)) := by
  generalize hk : s.val.length - i.val = k
  induction k using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    rw [fictionet_proto_domain_names.reg_name_loop, loop, reg_name_loop_body_effect, isRegName_at]
    by_cases h : i.val < s.val.length
    · simp only [h, ↓reduceDIte]
      by_cases hp : s.val[i.val].val = 37
      · simp only [hp, ↓reduceIte]
        by_cases enough : i.val + 3 ≤ s.val.length
        · simp only [enough, ↓reduceDIte]
          by_cases hh : (isHex s.val[i.val + 1] && isHex s.val[i.val + 2]) = true
          · obtain ⟨j, hj, hjv⟩ := add_ok i 3#usize (by scalar_tac)
            have hjv' : j.val = i.val + 3 := by simpa using hjv
            simp only [hh, ↓reduceIte, Bool.true_and, hj, bind_ok]
            rw [← fictionet_proto_domain_names.reg_name_loop,
              ih (s.val.length - j.val) (by omega) j (by omega) rfl, hjv']
          · simp [Bool.eq_false_iff.mpr hh]
        · simp [enough]
      · simp only [hp, ↓reduceIte]
        by_cases hc : isRegNameChar s.val[i.val] = true
        · obtain ⟨j, hj, hjv⟩ := add_one i (by scalar_tac)
          simp only [hc, ↓reduceIte, Bool.true_and, hj, bind_ok]
          rw [← fictionet_proto_domain_names.reg_name_loop,
            ih (s.val.length - j.val) (by omega) j (by omega) rfl, hjv]
        · simp [Bool.eq_false_iff.mpr hc]
    · simp [h]

theorem reg_name_effect (s : Slice U8) :
    fictionet_proto_domain_names.reg_name s = ok (isRegName s.val) := by
  simpa [fictionet_proto_domain_names.reg_name] using reg_name_loop_effect s 0#usize (by simp)

theorem same_reg_name_effect (a b : Slice U8) :
    fictionet_proto_domain_names.same_reg_name a b =
      ok (isRegName a.val && isRegName b.val && caseEq a.val b.val) := by
  simp only [fictionet_proto_domain_names.same_reg_name, reg_name_effect, case_equal_effect, bind_ok]
  cases isRegName a.val <;> cases isRegName b.val <;> simp

end DomainNamesProofs.Effect
