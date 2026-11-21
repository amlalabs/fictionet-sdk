import RfcAcceptance
import X509Codec
import X509PathExamples

/-! # X.509: the RFC acceptance test

The top theorems of this package, each checked by `#rfc_acceptance`
against `rfc/x509` (`X509Spec`) and `rfc/asn1` (`Asn1Spec`), and the
coverage of the spec's codec rules. See `core/verification/README.md`,
"The RFC acceptance test". The witness values are the RFC 8032 test
certificate of `X509PathExamples`; the mutant check accepts every
identifier, and each refutation shows it accepting the private-class
identifier 0, which no SEQUENCE encoding starts with.
-/

open Aeneas Aeneas.Std Result fictionet_proto_asn1 fictionet_proto_x509

namespace X509Acceptance

/-- The private-class, primitive identifier 0. -/
def private0 : asn1.Tag := ⟨.Private, false, 0#u32⟩

/-- Every SEQUENCE encoding starts with the universal constructed identifier
16, never with `private0`. -/
theorem sequence_not_private0 (cs : List Asn1Spec.Node) :
    (Asn1Spec.readIdentifier (X509Spec.seqDer cs).encode).map (fun r => (r.1, r.2.1)) ≠
      .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant private0.class).val.toNat,
        private0.number.val⟩, private0.constructed) := by
  simp only [X509Spec.seqDer, Asn1Spec.Node.encode, List.append_assoc,
    Asn1Spec.readIdentifier_build, Except.map, ne_eq, Except.ok.injEq, Prod.mk.injEq]
  simp [private0]

#rfc_acceptance X509Codec.certificate_tag_rfc
  (witness := ⟨X509Spec.Path.Examples.leaf.cert, private0, trivial⟩)
  (mutant x509.accepts := fun _ _ _ => ok true)
  (refutes := fun claim => sequence_not_private0 _
    ((claim X509Spec.Path.Examples.leaf.cert private0).mp rfl))
  (pin := 15272553019447427675)

#rfc_acceptance X509Codec.tbs_certificate_tag_rfc
  (witness := ⟨X509Spec.Path.Examples.leaf.cert.tbsCertificate, private0, trivial⟩)
  (mutant x509.accepts := fun _ _ _ => ok true)
  (refutes := fun claim => sequence_not_private0 _
    ((claim X509Spec.Path.Examples.leaf.cert.tbsCertificate private0).mp rfl))
  (pin := 10371971389513227426)

#rfc_acceptance X509Codec.algorithm_identifier_tag_rfc
  (witness := ⟨X509Spec.Path.Examples.leaf.cert.signatureAlgorithm, private0, trivial⟩)
  (mutant x509.accepts := fun _ _ _ => ok true)
  (refutes := fun claim => sequence_not_private0 _
    ((claim X509Spec.Path.Examples.leaf.cert.signatureAlgorithm private0).mp rfl))
  (pin := 2585194852280008825)

#rfc_acceptance X509Codec.name_tag_rfc
  (witness := ⟨X509Spec.Path.Examples.leaf.cert.tbsCertificate.issuer, private0, trivial⟩)
  (mutant x509.accepts := fun _ _ _ => ok true)
  (refutes := fun claim => sequence_not_private0 _
    ((claim X509Spec.Path.Examples.leaf.cert.tbsCertificate.issuer private0).mp rfl))
  (pin := 6902887489809302625)

#rfc_acceptance X509Codec.validity_tag_rfc
  (witness := ⟨X509Spec.Path.Examples.leaf.cert.tbsCertificate.validity, private0, trivial⟩)
  (mutant x509.accepts := fun _ _ _ => ok true)
  (refutes := fun claim => sequence_not_private0 _
    ((claim X509Spec.Path.Examples.leaf.cert.tbsCertificate.validity private0).mp rfl))
  (pin := 7145003401905388666)

#rfc_acceptance X509Codec.public_key_info_tag_rfc
  (witness := ⟨X509Spec.Path.Examples.leaf.cert.tbsCertificate.subjectPublicKeyInfo, private0,
    trivial⟩)
  (mutant x509.accepts := fun _ _ _ => ok true)
  (refutes := fun claim => sequence_not_private0 _
    ((claim X509Spec.Path.Examples.leaf.cert.tbsCertificate.subjectPublicKeyInfo private0).mp
      rfl))
  (pin := 9311542725558035761)

#rfc_acceptance X509Codec.extension_tag_rfc
  (witness := ⟨⟨X509Spec.oidCertificatePolicies, false, []⟩, private0, trivial⟩)
  (mutant x509.accepts := fun _ _ _ => ok true)
  (refutes := fun claim => sequence_not_private0 _
    ((claim ⟨X509Spec.oidCertificatePolicies, false, []⟩ private0).mp rfl))
  (pin := 16095834270433691169)

#rfc_coverage (spec := X509ProtoSpec)
  X509Spec.Certificate.der => X509Codec.certificate_tag_rfc
  X509Spec.TBSCertificate.der => X509Codec.tbs_certificate_tag_rfc
  X509Spec.AlgorithmIdentifier.der => X509Codec.algorithm_identifier_tag_rfc
  X509Spec.DName.der => X509Codec.name_tag_rfc
  X509Spec.Validity.der => X509Codec.validity_tag_rfc
  X509Spec.SubjectPublicKeyInfo.der => X509Codec.public_key_info_tag_rfc
  X509Spec.Extension.der => X509Codec.extension_tag_rfc
  X509Spec.Denotes => not covered
  X509Spec.ParserSpec => not covered
  X509Spec.EncoderSpec => not covered
  X509Spec.Certificate.Syntax => not covered
  X509Spec.GeneralName.der => not covered
  X509Spec.Time.der => not covered
  X509Spec.ExtDecodes => not covered

end X509Acceptance
