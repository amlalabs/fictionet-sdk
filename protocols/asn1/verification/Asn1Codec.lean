import Asn1.Facts.ProtoSpec
import Library
import FictionetProtoAsn1.Groups.asn1_GetHeader_advance_byte_closure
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

/-- For a tag number from 31 up, the translated emitter's first octet is the
X.690 8.1.2.4.1 leading octet (bits 5 to 1 all one), and the spec's
identifier octets are that octet followed by the base-128 groups. -/
theorem high_identifier_first (h : asn1.Header) (hn : 31 ≤ h.tag.number.val) :
    ∃ b : U8, h.first_octet = ok b ∧
      Asn1Spec.identifierOctets (tag h.tag) h.tag.constructed =
        UInt8.ofNat b.val :: Asn1Spec.markContinuation (Asn1Spec.base128 h.tag.number.val) := by
  have hmin : core.cmp.impls.OrdU32.min h.tag.number 31#u32 = 31#u32 := by
    apply UScalar.eq_of_val_eq
    rw [core.cmp.impls.OrdU32.min_val, min_eq_right]
    scalar_tac
  have hc : (UScalar.cast .U8 (31#u32 : U32)).val = 31 := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq] <;> simp
  refine ⟨(classOctet h.tag.class ||| formOctet h.tag.constructed) |||
    UScalar.cast .U8 (31#u32 : U32), ?_, ?_⟩
  · cases hc' : h.tag.class <;> cases hf : h.tag.constructed <;>
      simp only [asn1.Header.first_octet, hc', hf, hmin, lift, bind_ok, classOctet, formOctet,
        Bool.false_eq_true, ↓reduceIte]
  · have hlong : ¬ (tag h.tag).number ≤ 30 := by change ¬ h.tag.number.val ≤ 30; omega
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

private theorem constructedBit (b : U8) :
    (b &&& 32#u8 != 0#u8) = (b.val / 32 % 2 == 1) := by
  have low : (b.val &&& 32) % 32 = 0 := by
    change (b.val &&& 32) % 2^5 = _
    rw [Nat.and_mod_two_pow]
    change (b.val % 32 &&& 0) = 0
    exact Nat.and_zero _
  have high : (b.val &&& 32) / 32 = b.val / 32 % 2 := by
    change (b.val &&& 32) / 2^5 = _
    rw [Nat.and_div_two_pow]
    change (b.val / 32 &&& (2^1 - 1)) = b.val / 32 % 2
    exact Nat.and_two_pow_sub_one_eq_mod _ 1
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, beq_iff_eq]
  constructor
  · intro h
    by_contra he
    apply h
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and]
    change b.val &&& 32 = 0
    omega
  · intro h he
    have heq := UScalar.val_eq_of_eq he
    rw [UScalar.val_and] at heq
    change b.val &&& 32 = 0 at heq
    omega

private def readClass (code : U8) : Result asn1.Class :=
  match code with
  | 0#uscalar => ok .Universal
  | 1#uscalar => ok .Application
  | 2#uscalar => ok .ContextSpecific
  | _ => ok .Private

private theorem readClass_spec (code : U8) (hcode : code.val < 4) :
    ∃ c, readClass code = ok c ∧ tagClass c = Asn1Spec.TagClass.ofBits code.val := by
  unfold readClass
  split
  · exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩
  · rename_i _ h0 h1 h2
    have hn (n : Nat) (h : n < 256) (ne : code ≠ ⟨BitVec.ofNat 8 n⟩) :
        code.val ≠ n := by
      intro he
      apply ne
      apply UScalar.eq_of_val_eq
      change code.val = n % 256
      rw [Nat.mod_eq_of_lt h]
      exact he
    have hn0 := hn 0 (by decide) h0
    have hn1 := hn 1 (by decide) h1
    have hn2 := hn 2 (by decide) h2
    refine ⟨.Private, rfl, ?_⟩
    unfold Asn1Spec.TagClass.ofBits
    rw [Nat.mod_eq_of_lt hcode]
    split <;> first | rfl | contradiction

/-- On a short identifier the translated reader advances to the length
field and recovers the X.690 class, form and number. It takes one octet
and leaves the following bytes for the length and contents. -/
theorem short_identifier_decode (s : asn1.GetHeader) (b : U8) (hstart : s.phase = 0#u8)
    (hroom : s.octets.val < Usize.max) (hshort : b.val % 32 < 31) (rest : Asn1Spec.Bytes) :
    ∃ t, s.advance_byte b = ok (.Ok none, t) ∧ t.phase = 2#u8 ∧
      t.octets.val = s.octets.val + 1 ∧
      Asn1Spec.readIdentifier (UInt8.ofNat b.val :: rest) =
        .ok (tag t.tag, t.tag.constructed, rest) := by
  obtain ⟨next, hnext, hval⟩ : ∃ next : Usize,
      Usize.checked_add s.octets 1#usize = some next ∧ next.val = s.octets.val + 1 := by
    have h := Usize.checked_add_bv_spec s.octets 1#usize
    split at h
    · rename_i next hnext
      exact ⟨_, hnext, h.2.1⟩
    · scalar_tac
  obtain ⟨code, hcode, hcval, _⟩ := Library.ok_of_spec
    (U8.ShiftRight_IScalar_spec b 6#i32 (by decide) (by decide))
  have hclassNum : code.val = b.val / 64 := by
    simpa [Nat.shiftRight_eq_div_pow] using hcval
  have hwidth : b.val < 256 := b.bv.isLt
  obtain ⟨cls, hclass, hcls⟩ := readClass_spec code (by omega)
  let num := core.convert.num.FromU32U8.from (b &&& 31#u8)
  have hnum : num.val = b.val % 32 := by
    dsimp only [num]
    rw [core.convert.num.FromU32U8.from_val_eq, UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod b.val 5
  have hlt : num ≠ 31#u32 := by
    intro h
    rw [h] at hnum
    scalar_tac
  let t : asn1.GetHeader := { s with
    phase := 2#u8
    octets := next
    tag := ⟨cls, b &&& 32#u8 != 0#u8, num⟩ }
  refine ⟨t, ?_, rfl, hval, ?_⟩
  · simp only [asn1.GetHeader.advance_byte, lift, bind_ok, hnext, core.option.Option.ok_or,
      Library.result_branch_ok, hstart, hcode, show
        core.convert.num.FromU32U8.from (b &&& 31#u8) ≠ 31#u32 from hlt, ↓reduceIte]
    change Std.bind (readClass code) (fun c =>
      ok ((.Ok none : core.result.Result (Option asn1.Header) asn1.Error),
        { t with tag := ⟨c, b &&& 32#u8 != 0#u8, num⟩ })) = _
    rw [hclass, bind_ok]
  · have hbyte : (UInt8.ofNat b.val).toNat = b.val := Nat.mod_eq_of_lt hwidth
    simp only [Asn1Spec.readIdentifier, hbyte, hshort, ↓reduceIte, t, tag, hnum,
      hcls, hclassNum, constructedBit]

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
  obtain ⟨t, hstep, hphase, _, hparsed⟩ := short_identifier_decode s b hs hroom hshort []
  have htag := hparsed.symm.trans hread
  simp only [Except.ok.injEq, Prod.mk.injEq, and_true] at htag
  exact ⟨b, t, hemit, hstep, hphase, htag.1, htag.2⟩

#print axioms short_identifier_decode
#print axioms short_identifier_translated_round_trip

end Asn1Codec
