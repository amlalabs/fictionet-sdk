import Library
import FictionetProtoAsn1
import CharsetsProofs.Effect.Checks
import Asn1Proofs.Effect.Base

/-! # Effect lemmas for primitive ASN.1 content checkers

Pure effect lemmas for `Check::new`, `Check::finish_byte`, `Check::advance_byte`,
`boolean_byte`, `boolean_finish`, `integer_byte`, `integer_finish`, `mask`,
`bits_byte`, `bits_finish`, `Check::oid_byte`, `oid_finish`, `text_byte`,
`text_finish`, `Check::escape_char`, and `Check::ia5_byte`, with no RFC spec imports. -/

open Aeneas Aeneas.Std Result fictionet_proto_asn1
open Asn1Proofs.Effect

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Asn1Proofs.Effect

/-- Initial state produced by `Check::new`. -/
structure CheckNewOut (t : asn1.Tag) where
  s0 : asn1.Check
  call : asn1.Check.new t = ok s0
  resultEq : s0.result = .Ok ()
  tagEq : s0.tag = t
  countEq : s0.count = 0#usize
  continuedEq : s0.continued = false
  escapeEq : s0.escape = false
  digitsEq : s0.digits = 0#u8
  codeEq : s0.code = 0#u32
  minimumEq : s0.minimum = 0#u32
  timePhaseEq : s0.time_phase = 0#u8
  timeDigitsEq : s0.time_digits = 0#usize
  timeValueEq : s0.time_value = 0#u64
  fractionEq : s0.fraction = 0#usize

theorem check_new_effect (t : asn1.Tag) : Nonempty (CheckNewOut t) :=
  ⟨{
    s0 := _
    call := rfl
    resultEq := rfl
    tagEq := rfl
    countEq := rfl
    continuedEq := rfl
    escapeEq := rfl
    digitsEq := rfl
    codeEq := rfl
    minimumEq := rfl
    timePhaseEq := rfl
    timeDigitsEq := rfl
    timeValueEq := rfl
    fractionEq := rfl
  }⟩

theorem finish_byte_effect (s : asn1.Check) (b : U8) :
    ∃ n : Usize, n.val = min (s.count.val + 1) Usize.max ∧
      asn1.Check.finish_byte s b =
        ok { s with count := n, first := if s.count.val = 0 then b else s.first, last := b } := by
  refine ⟨core.num.Usize.saturating_add s.count 1#usize, ?_, ?_⟩
  · rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq, Nat.min_comm]; rfl
  have hz : (s.count = 0#usize) ↔ s.count.val = 0 := by
    constructor
    · intro h; simp [h]
    · intro h; scalar_tac
  simp only [asn1.Check.finish_byte, lift, bind_tc_ok]
  by_cases h0 : s.count.val = 0
  · have : s.count = 0#usize := hz.2 h0; simp [this, h0]
  · have : ¬ s.count = 0#usize := fun h => h0 (hz.1 h); simp [this, h0]

theorem advance_byte_univ_effect (s : asn1.Check) (b : U8)
    (hcls : s.tag.class = .Universal) (r : core.result.Result Unit asn1.Error) (s1 : asn1.Check)
    (hc : asn1.Check.content_byte s b .Der = ok (r, s1)) :
    asn1.Check.advance_byte s b .Der =
      (match r with
       | .Ok () => do
         let s2 ← asn1.Check.finish_byte s1 b
         ok (.Ok (), s2)
       | .Err e => ok (.Err e, s1)) := by
  cases r with
  | Ok u =>
    cases u
    simp [asn1.Check.advance_byte, hcls, class_ne_universal_effect, hc, Library.result_branch_ok]
  | Err e =>
    simp [asn1.Check.advance_byte, hcls, class_ne_universal_effect, hc,
      Library.result_branch_err, Library.result_residual_same]

theorem boolean_byte_der_effect (count : Usize) (b : U8) :
    asn1.boolean_byte count b .Der =
      ok (if count.val ≠ 0 ∨ (b.val ≠ 0 ∧ b.val ≠ 255) then .Err .Boolean else .Ok ()) := by
  have h1 : (count != 0#usize) = decide (count.val ≠ 0) := by
    by_cases h : count.val = 0
    · have : count = 0#usize := by scalar_tac
      simp [this, h]
    · have : count ≠ 0#usize := by intro e; subst e; simp at h
      simp [this, h]
  have h2 : (b != 0#u8) = decide (b.val ≠ 0) := by
    by_cases h : b.val = 0
    · have : b = 0#u8 := by scalar_tac
      simp [this, h]
    · have : b ≠ 0#u8 := by intro e; subst e; simp at h
      simp [this, h]
  have h3 : (b != 255#u8) = decide (b.val ≠ 255) := by
    by_cases h : b.val = 255
    · have : b = 255#u8 := by scalar_tac
      simp [this, h]
    · have : b ≠ 255#u8 := by intro e; subst e; simp at h
      simp [this, h]
  unfold asn1.boolean_byte
  rw [h1]
  by_cases hc : count.val ≠ 0
  · simp [hc]
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, h2, h3, false_or]
    by_cases hb : b.val ≠ 0 ∧ b.val ≠ 255
    · simp [hb]
    · simp only [hb, ↓reduceIte]
      simp only [not_and_or, ne_eq, not_not] at hb
      rcases hb with hb | hb <;> simp [hb]

theorem boolean_finish_effect (count : Usize) :
    asn1.boolean_finish count = ok (if count = 1#usize then .Ok () else .Err .Boolean) := by
  unfold asn1.boolean_finish
  by_cases h : count = 1#usize <;> simp [h]

theorem integer_byte_effect (count : Usize) (first b : U8) :
    asn1.integer_byte count first b =
      ok (if count.val = 1 ∧ ((first.val = 0 ∧ b.val < 128) ∨ (first.val = 255 ∧ 128 ≤ b.val))
        then .Err .Integer else .Ok ()) := by
  unfold asn1.integer_byte
  split_ifs <;> (simp_all; try scalar_tac)

theorem integer_finish_effect (count : Usize) :
    asn1.integer_finish count = ok (if count = 0#usize then .Err .Integer else .Ok ()) := by
  unfold asn1.integer_finish
  by_cases h : count = 0#usize <;> simp [h]

theorem bits_byte_effect (count : Usize) (b : U8) :
    asn1.bits_byte count b =
      ok (if count.val = 0 ∧ 7 < b.val then .Err .Bits else .Ok ()) := by
  unfold asn1.bits_byte
  by_cases h : count.val = 0 ∧ 7 < b.val
  · have : count = 0#usize ∧ b > 7#u8 := by constructor <;> scalar_tac
    simp [h, this]
  · have : ¬ (count = 0#usize ∧ b > 7#u8) := fun ⟨h1, h2⟩ => h ⟨by scalar_tac, by scalar_tac⟩
    simp only [Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq, this, ↓reduceIte, h]

theorem mask_effect (u : U8) (h : u.val ≤ 7) :
    ∃ m : U8, asn1.mask u = ok (.Ok m) ∧ m.val = 2 ^ u.val - 1 := by
  have h' : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨ u.val = 5 ∨
      u.val = 6 ∨ u.val = 7 := by omega
  rcases h' with h' | h' | h' | h' | h' | h' | h' | h'
  · obtain rfl : u = 0#u8 := UScalar.eq_of_val_eq h'; exact ⟨_, rfl, rfl⟩
  · obtain rfl : u = 1#u8 := UScalar.eq_of_val_eq h'; exact ⟨_, rfl, rfl⟩
  · obtain rfl : u = 2#u8 := UScalar.eq_of_val_eq h'; exact ⟨_, rfl, rfl⟩
  · obtain rfl : u = 3#u8 := UScalar.eq_of_val_eq h'; exact ⟨_, rfl, rfl⟩
  · obtain rfl : u = 4#u8 := UScalar.eq_of_val_eq h'; exact ⟨_, rfl, rfl⟩
  · obtain rfl : u = 5#u8 := UScalar.eq_of_val_eq h'; exact ⟨_, rfl, rfl⟩
  · obtain rfl : u = 6#u8 := UScalar.eq_of_val_eq h'; exact ⟨_, rfl, rfl⟩
  · obtain rfl : u = 7#u8 := UScalar.eq_of_val_eq h'; exact ⟨_, rfl, rfl⟩

theorem and_mask_val (l m : U8) (u : Nat) (hm : m.val = 2 ^ u - 1) :
    (l &&& m).val = l.val % 2 ^ u := by
  rw [UScalar.val_and, hm]
  exact Nat.and_two_pow_sub_one_eq_mod l.val u

theorem bits_finish_zero_effect (first last : U8) :
    asn1.bits_finish 0#usize first last .Der = ok (.Err .Bits) := by
  unfold asn1.bits_finish
  simp

theorem bits_finish_effect (count : Usize) (first last : U8) (hf : first.val ≤ 7) :
    asn1.bits_finish count first last .Der =
      ok (if count.val = 0 ∨ (count.val = 1 ∧ first.val ≠ 0) ∨ last.val % 2 ^ first.val ≠ 0
        then .Err .Bits else .Ok ()) := by
  obtain ⟨m, hm, hmv⟩ := mask_effect first hf
  have hand := and_mask_val last m first.val hmv
  generalize hD : last.val % 2 ^ first.val = D at hand
  unfold asn1.bits_finish
  simp only [hm, bind_tc_ok, bind_ok, Library.result_branch_ok, lift]
  split_ifs <;> simp_all <;> scalar_tac

theorem oid_byte_effect (s : asn1.Check) (b : U8) :
    asn1.Check.oid_byte s b =
      ok (if b.val = 128 ∧ s.continued = false then (.Err .Oid, s)
        else (.Ok (), { s with continued := decide (128 ≤ b.val) })) := by
  unfold asn1.Check.oid_byte
  split_ifs <;> simp_all <;> scalar_tac

theorem oid_finish_effect (count : Usize) (continued : Bool) :
    asn1.oid_finish count continued =
      ok (if count = 0#usize ∨ continued = true then .Err .Oid else .Ok ()) := by
  unfold asn1.oid_finish
  by_cases h0 : count = 0#usize <;> cases continued <;> simp [h0]

theorem text_byte_effect (a : Bool) :
    asn1.text_byte a = ok (if a then .Ok () else .Err .Charset) := by
  cases a <;> rfl

theorem text_finish_effect (a : Bool) :
    asn1.text_finish a = ok (if a then .Ok () else .Err .Charset) := by
  cases a <;> rfl

/-- Escape-sequence state step used by `Check::escape_char`. -/
def escStepNat (e : Bool) (ch : Nat) : Bool :=
  decide (ch = 0x1B) || (e && (decide (ch = 0) || (decide (0x20 ≤ ch) && decide (ch ≤ 0x2F))))

theorem escape_char_effect (s : asn1.Check) (ch : U32) :
    asn1.Check.escape_char s ch =
      ok (if s.escape = true ∧ 48 ≤ ch.val ∧ ch.val ≤ 126 then (.Err .Charset, s)
        else (.Ok (), { s with escape := escStepNat s.escape ch.val })) := by
  unfold asn1.Check.escape_char
  have hb : ((ch = 27#u32) || (s.escape && ((ch = 0#u32) || ((ch >= 32#u32) && (ch <= 47#u32))))) =
      escStepNat s.escape ch.val := by
    unfold escStepNat
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> (intro h; scalar_tac)
  rw [hb]
  split_ifs <;> simp_all <;> scalar_tac

theorem ia5_byte_effect (s : asn1.Check) (b : U8) :
    asn1.Check.ia5_byte s b =
      ok (if 128 ≤ b.val ∨ (s.escape = true ∧ 0x30 ≤ b.val ∧ b.val ≤ 0x7E) then (.Err .Charset, s)
        else (.Ok (), { s with escape := escStepNat s.escape b.val })) := by
  unfold asn1.Check.ia5_byte
  simp only [lift, bind_tc_ok, bind_ok, CharsetsRepertoire.is_ia5_effect,
    core.convert.num.FromU32U8.from_val_eq]
  by_cases h : 128 ≤ b.val
  · simp [h, show ¬ b.val < 0x80 by omega]
  · simp only [show b.val < 0x80 by omega, decide_true, ↓reduceIte, lift, bind_tc_ok, bind_ok,
      escape_char_effect, core.convert.num.FromU32U8.from_val_eq, h, false_or]

end Asn1Proofs.Effect
