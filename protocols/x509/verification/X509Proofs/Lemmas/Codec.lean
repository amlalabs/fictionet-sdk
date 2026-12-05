import Asn1Proofs.Lemmas.Codec
import Asn1.Spec.Header
import Asn1.Facts.ProtoSpec
import X509.Facts.ProtoSpec
import FictionetProtoX509.Groups.x509_is_time

/-!
# The translated X.509 identifier checks meet RFC 5280

`x509::accepts` decides, for each kind of element the X.509 parser reads,
whether an identifier may start it. For the RFC 5280 4.1 structures whose
DER encoding is a SEQUENCE (`X509Spec.Certificate.der`, `TBSCertificate.der`,
`AlgorithmIdentifier.der`, `DName.der`, `Validity.der`,
`SubjectPublicKeyInfo.der`, `Extension.der`), the theorems below say the
translated check accepts exactly the class, number and form
`Asn1Spec.readIdentifier` reads at the start of the RFC encoding of every
value of the structure.
-/

open Aeneas Aeneas.Std Result fictionet_proto_asn1 fictionet_proto_x509

namespace X509Codec

theorem tagClass_ofBits (c : asn1.Class) :
    Asn1Codec.tagClass c =
      Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant c).val.toNat := by
  cases c <;> simp [Asn1Codec.tagClass, asn1.Class.read_discriminant] <;> rfl

/-- A SEQUENCE identifier check against the identifier the spec reads at the
start of the encoding of any SEQUENCE node. -/
theorem sequence_check (t : asn1.Tag) (cs : List Asn1Spec.Node) :
    asn1.Tag.Insts.CoreCmpPartialEqTag.eq t ⟨.Universal, true, 16#u32⟩ = ok true ↔
      (Asn1Spec.readIdentifier (X509Spec.seqDer cs).encode).map (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed) := by
  rw [Asn1Codec.tag_eq]
  simp only [X509Spec.seqDer, Asn1Spec.Node.encode, List.append_assoc,
    Asn1Spec.readIdentifier_build, Except.map, ok.injEq, decide_eq_true_eq,
    Except.ok.injEq, Prod.mk.injEq]
  rw [← tagClass_ofBits]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.symm, h2.symm⟩

/-- RFC 5280 4.1, X.690 8.1.2: the translated certificate check accepts
exactly the identifier at the start of the DER encoding of every
certificate. -/
theorem certificate_tag_rfc (c : X509Spec.Certificate) (t : asn1.Tag) :
    x509.accepts .Certificate t false = ok true ↔
      (Asn1Spec.readIdentifier c.der.encode).map (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.SEQUENCE,
    asn1.Tag.universal, asn1.Tag.as_constructed, bind_ok]
  exact sequence_check t _

/-- RFC 5280 4.1.1.1, 4.1.2: the same for tbsCertificate. -/
theorem tbs_certificate_tag_rfc (c : X509Spec.TBSCertificate) (t : asn1.Tag) :
    x509.accepts .TbsCertificate t false = ok true ↔
      (Asn1Spec.readIdentifier c.der.encode).map (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.SEQUENCE,
    asn1.Tag.universal, asn1.Tag.as_constructed, bind_ok]
  exact sequence_check t _

/-- RFC 5280 4.1.1.2: the same for AlgorithmIdentifier. -/
theorem algorithm_identifier_tag_rfc (a : X509Spec.AlgorithmIdentifier) (t : asn1.Tag) :
    x509.accepts .AlgorithmIdentifier t false = ok true ↔
      (Asn1Spec.readIdentifier a.der.encode).map (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.SEQUENCE,
    asn1.Tag.universal, asn1.Tag.as_constructed, bind_ok]
  exact sequence_check t _

/-- RFC 5280 4.1.2.4: the same for Name. -/
theorem name_tag_rfc (n : X509Spec.DName) (t : asn1.Tag) :
    x509.accepts .Name t false = ok true ↔
      (Asn1Spec.readIdentifier n.der.encode).map (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.SEQUENCE,
    asn1.Tag.universal, asn1.Tag.as_constructed, bind_ok]
  exact sequence_check t _

/-- RFC 5280 4.1.2.5: the same for Validity. -/
theorem validity_tag_rfc (v : X509Spec.Validity) (t : asn1.Tag) :
    x509.accepts .Validity t false = ok true ↔
      (Asn1Spec.readIdentifier v.der.encode).map (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.SEQUENCE,
    asn1.Tag.universal, asn1.Tag.as_constructed, bind_ok]
  exact sequence_check t _

/-- RFC 5280 4.1.2.7: the same for SubjectPublicKeyInfo. -/
theorem public_key_info_tag_rfc (s : X509Spec.SubjectPublicKeyInfo) (t : asn1.Tag) :
    x509.accepts .PublicKeyInfo t false = ok true ↔
      (Asn1Spec.readIdentifier s.der.encode).map (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.SEQUENCE,
    asn1.Tag.universal, asn1.Tag.as_constructed, bind_ok]
  exact sequence_check t _

/-- RFC 5280 4.1.2.9: the same for Extension. -/
theorem extension_tag_rfc (e : X509Spec.Extension) (t : asn1.Tag) :
    x509.accepts .Extension t false = ok true ↔
      (Asn1Spec.readIdentifier e.der.encode).map (fun r => (r.1, r.2.1)) =
        .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat,
          t.number.val⟩, t.constructed) := by
  simp only [x509.accepts, Bool.false_eq_true, ↓reduceIte, asn1.Tag.SEQUENCE,
    asn1.Tag.universal, asn1.Tag.as_constructed, bind_ok]
  exact sequence_check t _

end X509Codec
