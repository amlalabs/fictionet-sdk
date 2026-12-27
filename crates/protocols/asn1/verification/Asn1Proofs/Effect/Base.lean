import Library
import FictionetProtoAsn1

/-! # Effect lemmas for ASN.1 base types, tags, and SET order admission

Each lemma states one translated function's result in terms of its input,
with no RFC spec imports. -/

open Aeneas Aeneas.Std Result fictionet_proto_asn1 fictionet_codec

namespace Asn1Proofs.Effect

deriving instance DecidableEq for asn1.Class
deriving instance DecidableEq for asn1.Rules
deriving instance DecidableEq for ber.Extent
deriving instance DecidableEq for asn1.Tag

theorem class_disc_val (c : asn1.Class) :
    (asn1.Class.read_discriminant c).val =
      match c with
      | .Universal => 0
      | .Application => 1
      | .ContextSpecific => 2
      | .Private => 3 := by
  cases c <;> simp [asn1.Class.read_discriminant]

theorem class_eq_effect (a b : asn1.Class) :
    asn1.Class.Insts.CoreCmpPartialEqClass.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [asn1.Class.Insts.CoreCmpPartialEqClass.eq, asn1.Class.read_discriminant]

theorem class_ne_universal_effect :
    core.cmp.PartialEq.ne.trait_default asn1.Class.Insts.CoreCmpPartialEqClass
      asn1.Class.Universal asn1.Class.Universal = ok false := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, class_eq_effect]

theorem rules_disc_val (r : asn1.Rules) :
    (asn1.Rules.read_discriminant r).val =
      match r with
      | .Ber => 0
      | .Der => 1 := by
  cases r <;> simp [asn1.Rules.read_discriminant]

theorem rules_eq_effect (a b : asn1.Rules) :
    asn1.Rules.Insts.CoreCmpPartialEqRules.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [asn1.Rules.Insts.CoreCmpPartialEqRules.eq, asn1.Rules.read_discriminant]

theorem extent_disc_val (e : ber.Extent) :
    (ber.Extent.read_discriminant e).val =
      match e with
      | .Definite _ => 0
      | .Indefinite => 1 := by
  cases e <;> simp [ber.Extent.read_discriminant]

theorem extent_eq_effect (a b : ber.Extent) :
    ber.Extent.Insts.CoreCmpPartialEqExtent.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [ber.Extent.Insts.CoreCmpPartialEqExtent.eq, ber.Extent.read_discriminant, lift]

theorem tag_eq_effect (a b : asn1.Tag) :
    asn1.Tag.Insts.CoreCmpPartialEqTag.eq a b = ok (decide (a = b)) := by
  obtain ⟨ac, af, an⟩ := a
  obtain ⟨bc, bf, bn⟩ := b
  by_cases hf : af = bf
  · subst bf
    by_cases hn : an = bn
    · subst bn
      cases ac <;> cases bc <;>
        simp [asn1.Tag.Insts.CoreCmpPartialEqTag.eq, class_eq_effect]
    · simp [asn1.Tag.Insts.CoreCmpPartialEqTag.eq, hn]
  · simp [asn1.Tag.Insts.CoreCmpPartialEqTag.eq, hf]

theorem tag_universal_effect (n : U32) :
    asn1.Tag.universal n = ok (asn1.Tag.mk .Universal false n) := by
  rfl

theorem tag_context_effect (n : U32) :
    asn1.Tag.context n = ok (asn1.Tag.mk .ContextSpecific false n) := by
  simp [asn1.Tag.context, asn1.Tag.universal]

theorem tag_as_constructed_effect (t : asn1.Tag) :
    asn1.Tag.as_constructed t = ok { t with constructed := true } := by
  simp [asn1.Tag.as_constructed]

theorem tag_boolean_effect :
    asn1.Tag.BOOLEAN = ok (asn1.Tag.mk .Universal false 1#u32) := by
  simp [asn1.Tag.BOOLEAN, asn1.Tag.universal]

theorem tag_integer_effect :
    asn1.Tag.INTEGER = ok (asn1.Tag.mk .Universal false 2#u32) := by
  simp [asn1.Tag.INTEGER, asn1.Tag.universal]

theorem tag_bit_string_effect :
    asn1.Tag.BIT_STRING = ok (asn1.Tag.mk .Universal false 3#u32) := by
  simp [asn1.Tag.BIT_STRING, asn1.Tag.universal]

theorem tag_octet_string_effect :
    asn1.Tag.OCTET_STRING = ok (asn1.Tag.mk .Universal false 4#u32) := by
  simp [asn1.Tag.OCTET_STRING, asn1.Tag.universal]

theorem tag_null_effect :
    asn1.Tag.NULL = ok (asn1.Tag.mk .Universal false 5#u32) := by
  simp [asn1.Tag.NULL, asn1.Tag.universal]

theorem tag_oid_effect :
    asn1.Tag.OID = ok (asn1.Tag.mk .Universal false 6#u32) := by
  simp [asn1.Tag.OID, asn1.Tag.universal]

theorem tag_enumerated_effect :
    asn1.Tag.ENUMERATED = ok (asn1.Tag.mk .Universal false 10#u32) := by
  simp [asn1.Tag.ENUMERATED, asn1.Tag.universal]

theorem tag_sequence_effect :
    asn1.Tag.SEQUENCE = ok (asn1.Tag.mk .Universal true 16#u32) := by
  simp [asn1.Tag.SEQUENCE, asn1.Tag.universal, asn1.Tag.as_constructed]

theorem tag_set_effect :
    asn1.Tag.SET = ok (asn1.Tag.mk .Universal true 17#u32) := by
  simp [asn1.Tag.SET, asn1.Tag.universal, asn1.Tag.as_constructed]

theorem tag_string_false_of_u17 (t : asn1.Tag) (hc : t.class = .Universal)
    (hn : t.number = 17#u32) :
    asn1.Tag.string t = ok false := by
  simp only [asn1.Tag.string, hc, class_eq_effect, decide_true, ↓reduceIte, bind_ok, hn]
  rfl

theorem max_length_octets_u8 : UScalar.cast .U8 asn1.MAX_LENGTH_OCTETS = 126#u8 := by
  unfold asn1.MAX_LENGTH_OCTETS
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq] <;> simp

theorem fed_found_effect {T : Type} (f : parse.Fed T) :
    parse.Fed.found f = ok (match f with | .More x => x | .Last x => x) := by
  cases f <;> rfl

/-- The class bits shifted into bits 8 and 7 of the identifier octet. -/
def classOctet : asn1.Class → U8
  | .Universal => 0#u8
  | .Application => 64#u8
  | .ContextSpecific => 128#u8
  | .Private => 192#u8

/-- The constructed flag bit (bit 6) of the identifier octet. -/
def formOctet (constructed : Bool) : U8 :=
  if constructed then 32#u8 else 0#u8

theorem header_first_octet_short_effect (h : asn1.Header) (hn : h.tag.number.val < 31) :
    h.first_octet =
      ok ((classOctet h.tag.class ||| formOctet h.tag.constructed) |||
        UScalar.cast .U8 h.tag.number) := by
  have hmin : core.cmp.impls.OrdU32.min h.tag.number 31#u32 = h.tag.number := by
    apply UScalar.eq_of_val_eq
    rw [core.cmp.impls.OrdU32.min_val, min_eq_left]
    scalar_tac
  cases hc' : h.tag.class <;> cases hf : h.tag.constructed <;>
    simp only [asn1.Header.first_octet, hc', hf, hmin, lift, bind_ok, classOctet, formOctet,
      Bool.false_eq_true, ↓reduceIte]

theorem header_first_octet_high_effect (h : asn1.Header) (hn : 31 ≤ h.tag.number.val) :
    h.first_octet =
      ok ((classOctet h.tag.class ||| formOctet h.tag.constructed) |||
        UScalar.cast .U8 (31#u32 : U32)) := by
  have hmin : core.cmp.impls.OrdU32.min h.tag.number 31#u32 = 31#u32 := by
    apply UScalar.eq_of_val_eq
    rw [core.cmp.impls.OrdU32.min_val, min_eq_right]
    scalar_tac
  cases hc' : h.tag.class <;> cases hf : h.tag.constructed <;>
    simp only [asn1.Header.first_octet, hc', hf, hmin, lift, bind_ok, classOctet, formOctet,
      Bool.false_eq_true, ↓reduceIte]

theorem open_admit_der_effect (o : asn1.Open) (p t : asn1.Tag)
    (hstr : asn1.Tag.string o.tag = ok false) (hord : o.ordered = true)
    (hprev : o.previous = some p) :
    let B := IScalar.hcast .U8 (asn1.Class.read_discriminant p.class)
    let A := IScalar.hcast .U8 (asn1.Class.read_discriminant t.class)
    asn1.Open.admit o t .Der =
      ok (if B.val < A.val ∨ (B.val = A.val ∧ p.number.val < t.number.val)
          then (.Ok (), { o with ordered := true, previous := some t })
          else (.Err .SetOrder, { o with ordered := true, previous := some p })) := by
  intro B A
  have hD : asn1.Rules.Insts.CoreCmpPartialEqRules.eq .Der .Der = ok true := rules_eq_effect .Der .Der
  simp only [asn1.Open.admit, hstr, hprev, hD, hord, bind_ok, lift, Bool.false_eq_true,
    ↓reduceIte, Bool.true_and]
  change (if (decide (B > A) || decide (B = A) && decide (p.number ≥ t.number)) = true then
      ok ((core.result.Result.Err asn1.Error.SetOrder : core.result.Result Unit asn1.Error),
        { o with ordered := true, previous := some p })
    else
      ok ((core.result.Result.Ok () : core.result.Result Unit asn1.Error),
        { o with ordered := true, previous := some t })) = _
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  by_cases hc : B.val < A.val ∨ (B.val = A.val ∧ p.number.val < t.number.val)
  · have hneg : ¬ (B > A ∨ (B = A ∧ p.number ≥ t.number)) := by
      rintro (h | ⟨h1, h2⟩)
      · have : A.val < B.val := by scalar_tac
        omega
      · have hBA : B.val = A.val := by rw [h1]
        have : t.number.val ≤ p.number.val := by scalar_tac
        omega
    simp only [hc, hneg, ↓reduceIte]
  · have hpos : B > A ∨ (B = A ∧ p.number ≥ t.number) := by
      by_cases hlt : A.val < B.val
      · left; scalar_tac
      · by_cases heq : B.val = A.val
        · right
          refine ⟨UScalar.eq_of_val_eq heq, ?_⟩
          have : ¬ p.number.val < t.number.val := fun h => hc (Or.inr ⟨heq, h⟩)
          scalar_tac
        · exfalso; exact hc (Or.inl (by omega))
    simp only [hc, hpos, ↓reduceIte]

end Asn1Proofs.Effect
