import Asn1ProtoSpec
import FictionetProtoAsn1.Groups.asn1_Header_first_octet

open Aeneas Aeneas.Std Result fictionet_proto_asn1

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
  obtain ⟨ac, af, an⟩ := a
  obtain ⟨bc, bf, bn⟩ := b
  by_cases hf : af = bf
  · subst bf
    by_cases hn : an = bn
    · subst bn
      cases ac <;> cases bc <;>
        simp [asn1.Tag.Insts.CoreCmpPartialEqTag.eq, asn1.Class.Insts.CoreCmpPartialEqClass.eq,
          asn1.Class.read_discriminant, tag, tagClass]
    · have hval : an.val ≠ bn.val := fun h => hn (UScalar.eq_of_val_eq h)
      simp [asn1.Tag.Insts.CoreCmpPartialEqTag.eq, hn, tag, hval]
  · simp [asn1.Tag.Insts.CoreCmpPartialEqTag.eq, hf]

private def classOctet : asn1.Class → U8
  | .Universal => 0#u8
  | .Application => 64#u8
  | .ContextSpecific => 128#u8
  | .Private => 192#u8

private def formOctet (constructed : Bool) : U8 :=
  if constructed then 32#u8 else 0#u8

private theorem class_form_value (cls : asn1.Class) (constructed : Bool) :
    (classOctet cls ||| formOctet constructed).val =
      (2 * (tagClass cls).bits + (if constructed then 1 else 0)) <<< 5 := by
  cases cls <;> cases constructed <;> rfl

/-- The translated emitter writes the X.690 short identifier for every
class, tag number 0 through 30, and primitive or constructed form. -/
theorem short_identifier_emit (h : asn1.Header) (hn : h.tag.number.val < 31) :
    ∃ b : U8, h.first_octet = ok b ∧
      Asn1Spec.identifierOctets (tag h.tag) h.tag.constructed = [UInt8.ofNat b.val] := by
  have hmin : core.cmp.impls.OrdU32.min h.tag.number 31#u32 = h.tag.number := by
    apply UScalar.eq_of_val_eq
    rw [core.cmp.impls.OrdU32.min_val, min_eq_left]
    scalar_tac
  have hc : (UScalar.cast .U8 h.tag.number).val = h.tag.number.val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
    scalar_tac
  refine ⟨(classOctet h.tag.class ||| formOctet h.tag.constructed) |||
    UScalar.cast .U8 h.tag.number, ?_, ?_⟩
  · cases hc' : h.tag.class <;> cases hf : h.tag.constructed <;>
      simp only [asn1.Header.first_octet, hc', hf, hmin, lift, bind_ok, classOctet, formOctet,
        Bool.false_eq_true, ↓reduceIte]
  · have hshort : (tag h.tag).number ≤ 30 := by change h.tag.number.val ≤ 30; omega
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

end Asn1Codec
