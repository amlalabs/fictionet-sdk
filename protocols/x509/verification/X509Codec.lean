import Asn1Codec
import X509ProtoSpec
import FictionetProtoX509.Groups.x509_is_time

open Aeneas Aeneas.Std Result fictionet_proto_asn1 fictionet_proto_x509

namespace X509Codec

/-- The certificate tag check on receipt requires the X.690 constructed
universal SEQUENCE identifier. It rejects a primitive SEQUENCE and a
tag of the same number in a different class. -/
theorem certificate_identifier_spec (t : asn1.Tag) :
    x509.accepts .Certificate t false =
      ok (decide (Asn1Codec.tag t = Asn1Spec.Tag.univ 16 ∧ t.constructed = true)) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.SEQUENCE,
    asn1.Tag.universal, asn1.Tag.as_constructed, bind_ok, Asn1Codec.tag_eq]
  rfl

/-- For every certificate, the identifier emitted by the shared ASN.1
header has the certificate specification's DER tag and is accepted by
the translated certificate tag check. -/
theorem certificate_identifier_agreement (c : X509Spec.Certificate)
    (length : fictionet_codec.ber.Extent) :
    ∃ t : asn1.Tag, ∃ b : U8,
      asn1.Header.first_octet ⟨t, length⟩ = ok b ∧
      X509Spec.identOctets c.der.tag true = [b.val] ∧
      x509.accepts .Certificate t false = ok true := by
  let t : asn1.Tag := ⟨.Universal, true, 16#u32⟩
  obtain ⟨b, hb, ho⟩ := Asn1Codec.short_identifier_emit ⟨t, length⟩
    (show (16#u32).val < 31 by decide)
  refine ⟨t, b, hb, ?_, ?_⟩
  · have he : [(48 : UInt8)] = [UInt8.ofNat b.val] := ho
    have hwidth : b.val < 256 := b.bv.isLt
    have hval := congrArg UInt8.toNat (List.cons.inj he).1
    change 48 = b.val % 256 at hval
    rw [Nat.mod_eq_of_lt hwidth] at hval
    change [48] = [b.val]
    rw [hval]
  · rw [certificate_identifier_spec]
    rfl

end X509Codec
