import Asn1.Facts.ProtoSpec
import Library
import Asn1Proofs.Effect.Base
import Asn1Proofs.Effect.Header

open Aeneas Aeneas.Std Result fictionet_proto_asn1 Asn1Proofs.Effect

namespace Asn1Codec

def tagClass : asn1.Class → Asn1Spec.TagClass
  | .Universal => .universal
  | .Application => .application
  | .ContextSpecific => .contextSpecific
  | .Private => .private

def tag (t : asn1.Tag) : Asn1Spec.Tag := ⟨tagClass t.class, t.number.val⟩

/-- Derived Rust tag equality compares the X.690 identifier fields. -/
theorem tag_eq (a b : asn1.Tag) :
    asn1.Tag.Insts.CoreCmpPartialEqTag.eq a b =
      ok (decide (tag a = tag b ∧ a.constructed = b.constructed)) := by
  rw [tag_eq_effect]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  obtain ⟨ac, af, an⟩ := a
  obtain ⟨bc, bf, bn⟩ := b
  simp only [tag, Asn1Spec.Tag.mk.injEq, asn1.Tag.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl⟩
  · rintro ⟨⟨hc, hn⟩, rfl⟩
    refine ⟨?_, rfl, UScalar.eq_of_val_eq hn⟩
    cases ac <;> cases bc <;> first | rfl | (simp [tagClass] at hc)

private theorem class_form_value (cls : asn1.Class) (constructed : Bool) :
    (classOctet cls ||| formOctet constructed).val =
      (2 * (tagClass cls).bits + (if constructed then 1 else 0)) <<< 5 := by
  cases cls <;> cases constructed <;> rfl

/-- The translated emitter writes the X.690 short identifier for every
class, tag number 0 through 30, and primitive or constructed form. -/
theorem short_identifier_emit (h : asn1.Header) (hn : h.tag.number.val < 31) :
    ∃ b : U8, h.first_octet = ok b ∧
      Asn1Spec.identifierOctets (tag h.tag) h.tag.constructed = [UInt8.ofNat b.val] := by
  have hc : (UScalar.cast .U8 h.tag.number).val = h.tag.number.val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
    scalar_tac
  refine ⟨(classOctet h.tag.class ||| formOctet h.tag.constructed) |||
    UScalar.cast .U8 h.tag.number, header_first_octet_short_effect h hn, ?_⟩
  have hshort : (tag h.tag).number ≤ 30 := by change h.tag.number.val ≤ 30; omega
  simp only [Asn1Spec.identifierOctets, hshort, ↓reduceIte, UScalar.val_or, hc]
  rw [← UScalar.val_or, class_form_value]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega : h.tag.number.val < 2 ^ 5)]
  congr 2
  change (tagClass h.tag.class).bits * 64 + (if h.tag.constructed then 32 else 0) +
    h.tag.number.val =
    (2 * (tagClass h.tag.class).bits + (if h.tag.constructed then 1 else 0)) <<< 5 +
      h.tag.number.val
  rw [Nat.shiftLeft_eq]
  cases h.tag.constructed <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- For a tag number from 31 up, the translated emitter's first octet is the
X.690 8.1.2.4.1 leading octet (bits 5 to 1 all one), and the spec's
identifier octets are that octet followed by the base-128 groups. -/
theorem high_identifier_first (h : asn1.Header) (hn : 31 ≤ h.tag.number.val) :
    ∃ b : U8, h.first_octet = ok b ∧
      Asn1Spec.identifierOctets (tag h.tag) h.tag.constructed =
        UInt8.ofNat b.val :: Asn1Spec.markContinuation (Asn1Spec.base128 h.tag.number.val) := by
  have hc : (UScalar.cast .U8 (31#u32 : U32)).val = 31 := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq] <;> simp
  refine ⟨(classOctet h.tag.class ||| formOctet h.tag.constructed) |||
    UScalar.cast .U8 (31#u32 : U32), header_first_octet_high_effect h hn, ?_⟩
  have hlong : ¬ (tag h.tag).number ≤ 30 := by change ¬ h.tag.number.val ≤ 30; omega
  simp only [Asn1Spec.identifierOctets, hlong, ↓reduceIte, UScalar.val_or, hc]
  rw [← UScalar.val_or, class_form_value]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega : 31 < 2 ^ 5)]
  congr 2
  change (tagClass h.tag.class).bits * 64 + (if h.tag.constructed then 32 else 0) + 31 =
    (2 * (tagClass h.tag.class).bits + (if h.tag.constructed then 1 else 0)) <<< 5 + 31
  rw [Nat.shiftLeft_eq]
  cases h.tag.constructed <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem short_identifier_read (cls : Asn1Spec.TagClass) (form : Bool) (n : Nat)
    (hn : n ≤ 30) (rest : Asn1Spec.Bytes) :
    Asn1Spec.readIdentifier (Asn1Spec.identifierOctets ⟨cls, n⟩ form ++ rest) =
      .ok (⟨cls, n⟩, form, rest) := by
  let first := cls.bits * 64 + (if form then 32 else 0) + n
  have hbits : cls.bits < 4 := by cases cls <;> decide
  have hwidth : first < 256 := by
    cases form <;> simp only [first, Bool.false_eq_true, ↓reduceIte] <;> omega
  have hcls : first / 64 = cls.bits := by
    cases form <;> simp only [first, Bool.false_eq_true, ↓reduceIte] <;> omega
  have hform : (first / 32 % 2 == 1) = form := by
    cases form <;> simp only [first, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, beq_eq_false_iff_ne] <;>
      omega
  have hnum : first % 32 = n := by
    cases form <;> simp only [first, Bool.false_eq_true, ↓reduceIte] <;> omega
  simp only [Asn1Spec.identifierOctets, hn, ↓reduceIte, List.singleton_append]
  change Asn1Spec.readIdentifier (UInt8.ofNat first :: rest) = _
  simp only [Asn1Spec.readIdentifier]
  change (if (first % 256) % 32 < 31 then
    Except.ok (Asn1Spec.Tag.mk (Asn1Spec.TagClass.ofBits (first % 256 / 64)) (first % 256 % 32),
      first % 256 / 32 % 2 == 1, rest) else _) = _
  rw [Nat.mod_eq_of_lt hwidth, hnum, hcls, hform, ite_eq_left (by omega : n < 31)]
  cases cls <;> rfl

/-- Reading a translated short identifier recovers its class, form and
number and leaves the following bytes untouched. -/
theorem short_identifier_round_trip (h : asn1.Header) (hn : h.tag.number.val < 31)
    (rest : Asn1Spec.Bytes) :
    ∃ b : U8, h.first_octet = ok b ∧
      Asn1Spec.readIdentifier (UInt8.ofNat b.val :: rest) =
        .ok (tag h.tag, h.tag.constructed, rest) := by
  obtain ⟨b, hb, he⟩ := short_identifier_emit h hn
  refine ⟨b, hb, ?_⟩
  rw [← List.singleton_append, ← he]
  exact short_identifier_read _ _ _ (by omega) rest

private theorem tagClass_classOf (b : U8) :
    tagClass (classOf b) = Asn1Spec.TagClass.ofBits (b.val / 64) := by
  have hb : b.val < 256 := b.bv.isLt
  unfold classOf Asn1Spec.TagClass.ofBits
  have hlt : b.val / 64 < 4 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  rcases (by omega : b.val / 64 = 0 ∨ b.val / 64 = 1 ∨ b.val / 64 = 2 ∨ b.val / 64 = 3) with h | h | h | h <;>
    simp [h, tagClass]

/-- On a short identifier the translated reader advances to the length
field and recovers the X.690 class, form and number. It takes one octet
and leaves the following bytes for the length and contents. -/
theorem short_identifier_decode (s : asn1.GetHeader) (b : U8) (hstart : s.phase = 0#u8)
    (hroom : s.octets.val < Usize.max) (hshort : b.val % 32 < 31) (rest : Asn1Spec.Bytes) :
    ∃ t, s.advance_byte b = ok (.Ok none, t) ∧ t.phase = 2#u8 ∧
      t.octets.val = s.octets.val + 1 ∧
      Asn1Spec.readIdentifier (UInt8.ofNat b.val :: rest) =
        .ok (tag t.tag, t.tag.constructed, rest) := by
  obtain ⟨hfirst⟩ := gh_advance_first_effect s b hstart hroom
  have hadv := hfirst.call
  have hne31 : b.val % 32 ≠ 31 := by omega
  simp only [hne31, ↓reduceIte] at hadv
  exists { s with
    phase := 2#u8
    octets := hfirst.o'
    tag := asn1.Tag.mk (classOf b) (decide (b.val / 32 % 2 = 1)) hfirst.num }
  refine ⟨hadv, rfl, hfirst.oVal, ?_⟩
  have hbyte : (UInt8.ofNat b.val).toNat = b.val := Nat.mod_eq_of_lt b.bv.isLt
  have hform : (b.val / 32 % 2 == 1) = decide (b.val / 32 % 2 = 1) := by
    by_cases h : b.val / 32 % 2 = 1 <;> simp [h]
  simp only [Asn1Spec.readIdentifier, hbyte, hshort, ↓reduceIte, tag, hfirst.numVal, tagClass_classOf, hform]

/-- The translated short-form writer and reader agree on every X.690
identifier field. The reader is positioned at the start of the length. -/
theorem short_identifier_translated_round_trip (h : asn1.Header) (s : asn1.GetHeader)
    (hn : h.tag.number.val < 31) (hs : s.phase = 0#u8) (hroom : s.octets.val < Usize.max) :
    ∃ b t, h.first_octet = ok b ∧ s.advance_byte b = ok (.Ok none, t) ∧
      t.phase = 2#u8 ∧ tag t.tag = tag h.tag ∧ t.tag.constructed = h.tag.constructed := by
  obtain ⟨b, hemit, hread⟩ := short_identifier_round_trip h hn []
  have hshort : b.val % 32 < 31 := by
    by_contra hlong
    have hbyte : (UInt8.ofNat b.val).toNat = b.val := Nat.mod_eq_of_lt b.bv.isLt
    simp only [Asn1Spec.readIdentifier, hbyte, hlong, ↓reduceIte] at hread
    cases hread
  obtain ⟨t, hdec⟩ := short_identifier_decode s b hs hroom hshort []
  have htag := hdec.2.2.2.symm.trans hread
  simp only [Except.ok.injEq, Prod.mk.injEq, and_true] at htag
  exists b, t
  refine ⟨hemit, hdec.1, hdec.2.1, ?_⟩
  exact ⟨htag.1, htag.2⟩

#print axioms short_identifier_decode
#print axioms short_identifier_translated_round_trip

end Asn1Codec
