module

public import JoseProofs.Effect.Jwk

/-!
# The translated JWK reader meets RFC 7517 and RFC 8037

Stated over the RFC spec alone (`rfc/jose`, `JoseProtoSpec`). The JSON
object the Rust reads through its `JsonObject` trait is described by the
RFC's `Object` and a map from the trait's handles to RFC `Value`s, as in
`JoseFieldsRfc`; base64url decoding by the RFC 7515 §2 encoding it inverts.

* `key_members_rfc`: every key `key_members` returns meets RFC 7517 §4 and
  RFC 8037 §2 JWK validation with the RFC 7515 §2 base64url
  (`RfcJwkValidation`) and duplicate refusal, its private seed included
  when present.
* `public_key_members_rfc`: every key `public_key_members` returns meets
  `RfcJwkValidation` with no private seed.
-/

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose

namespace JoseJwkRfc

/-- RFC 7517 §§4 and 4.3, RFC 8037 §2, RFC 7515 §2. For a JSON object view
whose member lookups, string comparisons and string copies are those of the
RFC object `members`, which has unique names, and a base64url decoder that
returns only the octets whose RFC 7515 §2 encoding it read, every key the
translated `key_members` returns meets JWK validation with duplicate
refusal: an Ed25519 OKP key whose `x`, and `d` when present, are the
base64url of its 32-octet public key and seed. -/
theorem key_members_rfc {B J : Type}
    (impl : compact.Base64Url B) (jsonImpl : json.JsonObject J) (doc : J) (source : Slice U8)
    (members : JoseProtoSpec.Object) (value : Usize → JoseProtoSpec.Value)
    (handle : Bytes → Option Usize)
    (unique : JoseProtoSpec.NamesUnique members)
    (member : ∀ fieldName : Slice U8, jsonImpl.member doc source fieldName = ok (handle fieldName.val))
    (found : ∀ fieldName : Bytes, (handle fieldName).map value = JoseProtoSpec.lookup fieldName members)
    (string : ∀ (i : Usize) (query : Slice U8),
      jsonImpl.string_eq doc source i query = ok (decide (value i = .text query.val)))
    (copies : ∀ (i : Usize) (output final : Slice U8) (n : Usize),
      jsonImpl.copy_text doc source i output = ok (.Ok n, final) →
      final.length = output.length ∧ n.val ≤ output.length ∧ value i = .text (final.val.take n.val))
    (decodes : ∀ (text output final : Slice U8) (n : Usize),
      impl.decode text output = ok (.Ok n, final) →
      ∃ raw, text.val = JoseProtoSpec.base64url raw ∧ n.val = raw.length ∧ raw.length ≤ output.length ∧
        final.val = raw ++ output.val.drop n.val)
    (key : jwk.Jwk) (accepted : jwk.key_members impl jsonImpl doc source = ok (.Ok key)) :
    JoseProtoSpec.RfcJwkValidation .reject members key.public.x.val (key.d.map (·.val)) :=
  key_members_effect impl jsonImpl doc source members value handle unique member found string copies
    decodes key accepted

/-- RFC 7517 §§4 and 4.3, RFC 8037 §2, RFC 7515 §2. Under the same JSON and
base64url descriptions, every key the translated `public_key_members`
returns meets JWK validation with duplicate refusal and no private seed. -/
theorem public_key_members_rfc {B J : Type}
    (impl : compact.Base64Url B) (jsonImpl : json.JsonObject J) (doc : J) (source : Slice U8)
    (members : JoseProtoSpec.Object) (value : Usize → JoseProtoSpec.Value)
    (handle : Bytes → Option Usize)
    (unique : JoseProtoSpec.NamesUnique members)
    (member : ∀ fieldName : Slice U8, jsonImpl.member doc source fieldName = ok (handle fieldName.val))
    (found : ∀ fieldName : Bytes, (handle fieldName).map value = JoseProtoSpec.lookup fieldName members)
    (string : ∀ (i : Usize) (query : Slice U8),
      jsonImpl.string_eq doc source i query = ok (decide (value i = .text query.val)))
    (copies : ∀ (i : Usize) (output final : Slice U8) (n : Usize),
      jsonImpl.copy_text doc source i output = ok (.Ok n, final) →
      final.length = output.length ∧ n.val ≤ output.length ∧ value i = .text (final.val.take n.val))
    (decodes : ∀ (text output final : Slice U8) (n : Usize),
      impl.decode text output = ok (.Ok n, final) →
      ∃ raw, text.val = JoseProtoSpec.base64url raw ∧ n.val = raw.length ∧ raw.length ≤ output.length ∧
        final.val = raw ++ output.val.drop n.val)
    (key : jwk.PublicJwk)
    (accepted : jwk.public_key_members impl jsonImpl doc source = ok (.Ok key)) :
    JoseProtoSpec.RfcJwkValidation .reject members key.x.val none :=
  public_key_members_effect impl jsonImpl doc source members value handle unique member found string
    copies decodes key accepted

end JoseJwkRfc
