import Library
import FictionetProtoAsn1
import Asn1Proofs.Effect.Base

/-! # Effect lemmas for `Check::content_byte` and `Check::finish` dispatch

Owns the single tag-number dispatch of `Check::content_byte` and
`Check::finish`, with no RFC spec imports. -/

open Aeneas Aeneas.Std Result fictionet_proto_asn1
open Asn1Proofs.Effect

namespace Asn1Proofs.Effect

section Dispatch
variable (s : asn1.Check) (b : U8)

theorem content_boolean_effect (hn : s.tag.number = 1#u32) :
    asn1.Check.content_byte s b .Der =
      (do let r ← asn1.boolean_byte s.count b .Der; ok (r, s)) := by
  unfold asn1.Check.content_byte; rw [hn]; rfl

theorem content_integer_effect (hn : s.tag.number = 2#u32) :
    asn1.Check.content_byte s b .Der =
      (do let r ← asn1.integer_byte s.count s.first b; ok (r, s)) := by
  unfold asn1.Check.content_byte; rw [hn]; rfl

theorem content_enumerated_effect (hn : s.tag.number = 10#u32) :
    asn1.Check.content_byte s b .Der =
      (do let r ← asn1.integer_byte s.count s.first b; ok (r, s)) := by
  unfold asn1.Check.content_byte; rw [hn]; rfl

theorem content_bits_effect (hn : s.tag.number = 3#u32) :
    asn1.Check.content_byte s b .Der =
      (do let r ← asn1.bits_byte s.count b; ok (r, s)) := by
  unfold asn1.Check.content_byte; rw [hn]; rfl

theorem content_octets_effect (hn : s.tag.number = 4#u32) :
    asn1.Check.content_byte s b .Der = ok (.Ok (), s) := by
  unfold asn1.Check.content_byte; rw [hn]; rfl

theorem content_null_effect (hn : s.tag.number = 5#u32) :
    asn1.Check.content_byte s b .Der = ok (.Err .Null, s) := by
  unfold asn1.Check.content_byte; rw [hn]; rfl

theorem content_numeric_effect (hn : s.tag.number = 18#u32) :
    asn1.Check.content_byte s b .Der =
      (do
        let i ← lift (core.convert.num.FromU32U8.from b)
        let a ← fictionet_proto_charsets.repertoire.is_numeric i
        let r ← asn1.text_byte a
        ok (r, s)) := by
  unfold asn1.Check.content_byte; rw [hn]; rfl

theorem content_printable_effect (hn : s.tag.number = 19#u32) :
    asn1.Check.content_byte s b .Der =
      (do
        let i ← lift (core.convert.num.FromU32U8.from b)
        let a ← fictionet_proto_charsets.repertoire.is_printable i
        let r ← asn1.text_byte a
        ok (r, s)) := by
  unfold asn1.Check.content_byte; rw [hn]; rfl

theorem content_visible_effect (hn : s.tag.number = 26#u32) :
    asn1.Check.content_byte s b .Der =
      (do
        let i ← lift (core.convert.num.FromU32U8.from b)
        let a ← fictionet_proto_charsets.repertoire.is_visible i
        let r ← asn1.text_byte a
        ok (r, s)) := by
  unfold asn1.Check.content_byte; rw [hn]; rfl

theorem content_oid_effect (hn : s.tag.number = 6#u32) :
    asn1.Check.content_byte s b .Der = asn1.Check.oid_byte s b := by
  unfold asn1.Check.content_byte; rw [hn]; rfl

theorem content_ia5_effect (hn : s.tag.number = 22#u32) :
    asn1.Check.content_byte s b .Der = asn1.Check.ia5_byte s b := by
  unfold asn1.Check.content_byte; rw [hn]; rfl

theorem content_utf8_effect (hn : s.tag.number = 12#u32) :
    asn1.Check.content_byte s b .Der = asn1.Check.utf8 s b := by
  unfold asn1.Check.content_byte; rw [hn]; rfl

theorem content_time_effect (hn : s.tag.number = 23#u32 ∨ s.tag.number = 24#u32) :
    asn1.Check.content_byte s b .Der = asn1.Check.time_byte s b .Der := by
  unfold asn1.Check.content_byte
  rcases hn with h | h <;> rw [h] <;> rfl

variable (hcls : s.tag.class = .Universal)
include hcls

theorem finish_number_effect :
    asn1.Check.finish s .Der = (match s.tag.number with
      | 1#uscalar => asn1.boolean_finish s.count
      | 2#uscalar => asn1.integer_finish s.count
      | 10#uscalar => asn1.integer_finish s.count
      | 3#uscalar => asn1.bits_finish s.count s.first s.last .Der
      | 6#uscalar => asn1.oid_finish s.count s.continued
      | 13#uscalar => asn1.oid_finish s.count s.continued
      | 12#uscalar => asn1.text_finish (s.digits = 0#u8)
      | 28#uscalar => asn1.text_finish ((s.digits = 0#u8) && (¬ s.escape))
      | 30#uscalar => asn1.text_finish ((s.digits = 0#u8) && (¬ s.escape))
      | 23#uscalar => asn1.Check.time_finish s .Der
      | 24#uscalar => asn1.Check.time_finish s .Der
      | _ => ok (.Ok ())) := by
  simp only [asn1.Check.finish, hcls, class_ne_universal_effect, bind_ok,
    Bool.false_eq_true, ↓reduceIte]
  rfl

theorem finish_boolean_effect (hn : s.tag.number = 1#u32) :
    asn1.Check.finish s .Der = asn1.boolean_finish s.count := by
  rw [finish_number_effect s hcls, hn]; rfl

theorem finish_integer_effect (hn : s.tag.number = 2#u32) :
    asn1.Check.finish s .Der = asn1.integer_finish s.count := by
  rw [finish_number_effect s hcls, hn]; rfl

theorem finish_enumerated_effect (hn : s.tag.number = 10#u32) :
    asn1.Check.finish s .Der = asn1.integer_finish s.count := by
  rw [finish_number_effect s hcls, hn]; rfl

theorem finish_bits_effect (hn : s.tag.number = 3#u32) :
    asn1.Check.finish s .Der = asn1.bits_finish s.count s.first s.last .Der := by
  rw [finish_number_effect s hcls, hn]; rfl

theorem finish_oid_effect (hn : s.tag.number = 6#u32) :
    asn1.Check.finish s .Der = asn1.oid_finish s.count s.continued := by
  rw [finish_number_effect s hcls, hn]; rfl

theorem finish_utf8_effect (hn : s.tag.number = 12#u32) :
    asn1.Check.finish s .Der = asn1.text_finish (s.digits = 0#u8) := by
  rw [finish_number_effect s hcls, hn]; rfl

theorem finish_time_effect (hn : s.tag.number = 23#u32 ∨ s.tag.number = 24#u32) :
    asn1.Check.finish s .Der = asn1.Check.time_finish s .Der := by
  rw [finish_number_effect s hcls]
  rcases hn with h | h <;> rw [h] <;> rfl

/-- Universal tag numbers whose `Check::finish` unconditionally returns `Ok ()`. -/
inductive FinishOtherTag : U32 → Prop where
  | octets : FinishOtherTag 4#u32
  | null : FinishOtherTag 5#u32
  | numeric : FinishOtherTag 18#u32
  | printable : FinishOtherTag 19#u32
  | ia5 : FinishOtherTag 22#u32
  | visible : FinishOtherTag 26#u32

theorem finish_other_effect (n : U32) (hn : s.tag.number = n) (h : FinishOtherTag n) :
    asn1.Check.finish s .Der = ok (.Ok ()) := by
  rw [finish_number_effect s hcls, hn]
  cases h <;> rfl

end Dispatch

end Asn1Proofs.Effect
