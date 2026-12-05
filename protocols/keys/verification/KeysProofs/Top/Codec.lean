import Asn1Proofs.Lemmas.Codec
import FictionetProtoKeys.Groups.keys_Kind_tag

open Aeneas Aeneas.Std Result fictionet_proto_asn1 fictionet_proto_keys

namespace KeysCodec

/-- The ASN.1 identifiers used by the key containers and their fields.
The Boolean records whether the identifier has the constructed bit. -/
def identifier : keys.Kind → Option (Asn1Spec.Tag × Bool)
  | .PrivateKeyInfo | .EcPrivateKey | .RsaPrivateKey | .OtherPrimeInfo
  | .AlgorithmIdentifier | .Attribute | .OtherPrimeInfos => some (Asn1Spec.Tag.univ 16, true)
  | .Attributes | .Parameters => some (⟨.contextSpecific, 0⟩, true)
  | .PublicKey => some (⟨.contextSpecific, 1⟩, true)
  | .AttributeValues => some (Asn1Spec.Tag.univ 17, true)
  | .Version | .Integer => some (Asn1Spec.Tag.univ 2, false)
  | .Ed25519PrivateKey | .X25519PrivateKey | .X448PrivateKey | .Ed448PrivateKey | .Octets =>
    some (Asn1Spec.Tag.univ 4, false)
  | .Oid => some (Asn1Spec.Tag.univ 6, false)
  | .Null => some (Asn1Spec.Tag.univ 5, false)
  | .Bits => some (Asn1Spec.Tag.univ 3, false)
  | .ImplicitBits => some (⟨.contextSpecific, 1⟩, false)
  | .Raw => none

private def wireTag (id : Asn1Spec.Tag × Bool) : asn1.Tag :=
  let cls := match id.1.cls with
    | .universal => asn1.Class.Universal
    | .application => asn1.Class.Application
    | .contextSpecific => asn1.Class.ContextSpecific
    | .private => asn1.Class.Private
  ⟨cls, id.2, ⟨BitVec.ofNat 32 id.1.number⟩⟩

/-- The translated key parser requests the ASN.1 identifier of every
schema field. Open values do not impose an identifier. -/
theorem identifier_spec (kind : keys.Kind) :
    ∃ t, keys.Kind.tag kind = ok t ∧
      t.map (fun t => (Asn1Codec.tag t, t.constructed)) = identifier kind := by
  refine ⟨(identifier kind).map wireTag, ?_, ?_⟩
  · cases kind <;>
      simp only [keys.Kind.tag, asn1.Tag.SEQUENCE, asn1.Tag.SET, asn1.Tag.INTEGER,
        asn1.Tag.OCTET_STRING, asn1.Tag.OID, asn1.Tag.NULL, asn1.Tag.BIT_STRING,
        asn1.Tag.context, asn1.Tag.universal, asn1.Tag.as_constructed, bind_ok] <;> rfl
  · cases kind <;> rfl

/-- All explicitly typed key fields use short identifiers. The translated
ASN.1 identifier emitter has the same reading as the key parser's
required identifier for every such field. -/
theorem identifier_round_trip {kind : keys.Kind} {t : asn1.Tag}
    (h : keys.Kind.tag kind = ok (some t)) (length : fictionet_codec.ber.Extent)
    (rest : Asn1Spec.Bytes) :
    ∃ b : U8, asn1.Header.first_octet ⟨t, length⟩ = ok b ∧
      Asn1Spec.readIdentifier (UInt8.ofNat b.val :: rest) =
        .ok (Asn1Codec.tag t, t.constructed, rest) ∧
      identifier kind = some (Asn1Codec.tag t, t.constructed) := by
  obtain ⟨expected, he, hid⟩ := identifier_spec kind
  rw [h] at he
  have htag := Result.ok_injective he
  subst expected
  have hshort : t.number.val < 31 := by
    cases kind <;> simp only [identifier, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hid
    all_goals first
      | contradiction
      | (have hn := congrArg Asn1Spec.Tag.number hid.1
         change t.number.val = _ at hn
         simp only [Asn1Spec.Tag.univ] at hn
         omega)
  obtain ⟨b, hb, hr⟩ := Asn1Codec.short_identifier_round_trip ⟨t, length⟩ hshort rest
  exact ⟨b, hb, hr, hid.symm⟩

end KeysCodec
