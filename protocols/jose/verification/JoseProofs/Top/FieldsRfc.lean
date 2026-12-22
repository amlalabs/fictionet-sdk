module

public import JoseProofs.Effect.Fields
public import FictionetProtoJose.Groups.jwt_RegisteredClaims
public import FictionetProtoJose.Groups.jwt_parse_claims

/-!
# The translated header, claims and thumbprint codecs meet the JOSE RFCs

Stated over the RFC spec alone (`rfc/jose`, `JoseProtoSpec`). The JSON
object the Rust reads through its `JsonObject` trait is described in each
statement by the RFC's own `Object` (its members in order, after escape
processing) and a map from the trait's handles to RFC `Value`s.

* `thumbprint_input_rfc`: `thumbprint_input` writes the RFC 7638 §3.2
  hash input `JoseProtoSpec.thumbprintInput` of the public key.
* `check_header_rfc`: `check_header` accepts a protected header exactly
  when it meets RFC 7515 §§4.1.1 and 5.2 (`CompactHeader`) for the
  fully specified `Ed25519` algorithm with no supported extension, names
  the caller's type, and has no `crit`, `b64` or `cty`, so its content is
  the direct JWT RFC 7519 §7.2 reads (`DirectJwtContent`).
* `parse_claims_rfc`: `parse_claims` succeeds exactly when the claims meet
  the RFC 7519 §4.1 grammar (`ClaimsGrammar`), and returns the source span
  of each registered claim that is present.
-/

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose

namespace JoseFieldsRfc

open JoseCodec JoseProtoSpec

/-- RFC 7638 §3.2, RFC 8037 §2. With an `encode` that writes
`JoseProtoSpec.base64url`, the translated `thumbprint_input` writes the
three required public members of the Ed25519 key in lexicographic order,
with no whitespace, across the whole 79-octet output. -/
theorem thumbprint_input_rfc {B : Type} (impl : compact.Base64Url B)
    (encodes : ∀ raw output : Slice U8,
      (JoseProtoSpec.base64url raw.val).length ≤ output.length →
      ∃ n output', impl.encode raw output = ok (.Ok n, output') ∧
        n.val = (JoseProtoSpec.base64url raw.val).length ∧
        output'.val = JoseProtoSpec.base64url raw.val ++ output.val.drop n.val)
    (key : jwk.PublicJwk) (output : Array U8 79#usize) :
    ∃ final, jwk.thumbprint_input impl key output = ok (.Ok (), final) ∧
      final.val = JoseProtoSpec.thumbprintInput JoseProtoSpec.base64url key.x.val :=
  translated_thumbprint_input impl JoseProtoSpec.base64url encodes key output
    (JoseProtoSpec.base64url_key_length _ (by simp))

/-- RFC 7515 §§4.1.1, 4.1.11 and 5.2 steps 4 and 5; RFC 7797 §§3 and 7.
For a JSON object view whose member lookups and string comparisons are
those of the RFC object `members`, which has unique names, the translated
`check_header` accepts exactly the headers that meet `CompactHeader` for
the `Ed25519` algorithm with no supported critical extension, under every
`crit` choice, with the encoded payload and direct (not nested) JWT
content (RFC 7519 §§5.2 and 7.2), that name the caller's nonempty type in
`typ`, and that have no `crit`, `b64` or `cty`. -/
theorem check_header_rfc {J : Type} (jsonImpl : json.JsonObject J) (doc : J)
    (source expected : Slice U8) (members : JoseProtoSpec.Object)
    (value : Usize → JoseProtoSpec.Value)
    (unique : JoseProtoSpec.NamesUnique members)
    (member : ∀ fieldName : Slice U8, ∃ found : Option Usize,
      jsonImpl.member doc source fieldName = ok found ∧
        found.map value = JoseProtoSpec.lookup fieldName.val members)
    (string : ∀ (handle : Usize) (query : Slice U8),
      jsonImpl.string_eq doc source handle query = ok (decide (value handle = .text query.val))) :
    jwt.check_header jsonImpl doc source expected = ok (.Ok ()) ↔
      JoseProtoSpec.CompactHeader (· = JoseProtoSpec.utf8 "Ed25519") (fun _ => False) members ∧
      (∀ critical : JoseProtoSpec.CriticalChoice, critical.Holds members) ∧
      JoseProtoSpec.JwtEncodedPayload members ∧ expected.val ≠ [] ∧
      JoseProtoSpec.lookup (JoseProtoSpec.utf8 "typ") members = some (.text expected.val) ∧
      JoseProtoSpec.lookup (JoseProtoSpec.utf8 "crit") members = none ∧
      JoseProtoSpec.lookup (JoseProtoSpec.utf8 "b64") members = none ∧
      JoseProtoSpec.DirectJwtContent members ∧
      JoseProtoSpec.lookup (JoseProtoSpec.utf8 "cty") members = none := by
  rw [translated_check_header_of_queries jsonImpl doc source expected members value unique
    (fun fieldName _ => member fieldName) (fun handle query _ => string handle query)]
  constructor
  · intro hg
    have crit := hg.crit
    have b64 := hg.encoded
    have cty := hg.cty
    refine ⟨⟨hg.unique, ⟨_, hg.alg, rfl⟩, by simp [CriticalRecipient, crit]⟩, fun critical => ?_,
      Or.inl b64, ?_⟩
    · cases critical <;> simp [CriticalChoice.Holds, CriticalProducer, crit]
    · refine ⟨hg.nonempty, hg.typ, crit, ?_⟩
      exact ⟨b64, by simp [DirectJwtContent, cty], cty⟩
  · intro h
    casesm* _ ∧ _
    have hch : JoseProtoSpec.CompactHeader (· = JoseProtoSpec.utf8 "Ed25519") (fun _ => False) members := by
      assumption
    obtain ⟨u, ⟨alg, hl, rfl⟩, _⟩ := hch
    exact {
      unique := u
      nonempty := by assumption
      alg := hl
      typ := by assumption
      crit := by assumption
      encoded := by assumption
      cty := by assumption
    }

/-- RFC 7519 §5.1: with the caller's type `JWT`, every header that
`check_header` accepts meets `TypRecommendation`. It names `JWT` in `typ`,
which the recommendation allows. -/
theorem check_header_typ_rfc {J : Type} (jsonImpl : json.JsonObject J) (doc : J)
    (source expected : Slice U8) (members : JoseProtoSpec.Object)
    (value : Usize → JoseProtoSpec.Value)
    (unique : JoseProtoSpec.NamesUnique members)
    (member : ∀ fieldName : Slice U8, ∃ found : Option Usize,
      jsonImpl.member doc source fieldName = ok found ∧
        found.map value = JoseProtoSpec.lookup fieldName.val members)
    (string : ∀ (handle : Usize) (query : Slice U8),
      jsonImpl.string_eq doc source handle query = ok (decide (value handle = .text query.val)))
    (typJwt : expected.val = JoseProtoSpec.utf8 "JWT") :
    jwt.check_header jsonImpl doc source expected = ok (.Ok ()) →
      JoseProtoSpec.TypRecommendation members := by
  intro h
  obtain ⟨_, _, _, hrest⟩ :=
    (check_header_rfc jsonImpl doc source expected members value unique member string).mp h
  have typ := hrest.2.1
  unfold JoseProtoSpec.TypRecommendation
  right
  rw [typ, typJwt]

/-- RFC 7519 §§4 and 4.1.1–4.1.7. For a JSON object view whose member
lookups, kinds and spans are those of the RFC object `members`, which has
unique names, the translated `parse_claims` returns `r` exactly when `r`
holds the span of each registered claim present and the claims meet the
RFC 7519 grammar: `iss`, `sub` and `jti` are strings, `aud` is a string or
an array of strings, and `exp`, `nbf` and `iat` are numbers. -/
theorem parse_claims_rfc {J : Type} (jsonImpl : json.JsonObject J) (doc : J)
    (source : Slice U8) (members : JoseProtoSpec.Object) (value : Usize → JoseProtoSpec.Value)
    (handle : Bytes → Option Usize) (range : Usize → json.Span)
    (unique : JoseProtoSpec.NamesUnique members)
    (member : ∀ fieldName : Slice U8, jsonImpl.member doc source fieldName = ok (handle fieldName.val))
    (found : ∀ fieldName : Bytes, (handle fieldName).map value = JoseProtoSpec.lookup fieldName members)
    (kind : ∀ i, ∃ k : json.Kind, jsonImpl.kind doc i = ok k ∧
      match value i with
      | .text _ => k = .String
      | .number _ => k = .Number
      | .texts _ => k = .Array
      | .bool _ => k ≠ .String ∧ k ≠ .Number
      | .other => k ≠ .String ∧ k ≠ .Number)
    (strings : ∀ i, jsonImpl.kind doc i = ok .Array →
      jsonImpl.strings doc i = ok (match value i with | .texts _ => true | _ => false))
    (span : ∀ i, jsonImpl.span doc i = ok (range i)) (r : jwt.RegisteredClaims) :
    jwt.parse_claims jsonImpl doc source = ok (.Ok r) ↔
      r = jwt.RegisteredClaims.mk ((handle (JoseProtoSpec.utf8 "iss")).map range)
        ((handle (JoseProtoSpec.utf8 "sub")).map range)
        ((handle (JoseProtoSpec.utf8 "aud")).map range)
        ((handle (JoseProtoSpec.utf8 "exp")).map range)
        ((handle (JoseProtoSpec.utf8 "nbf")).map range)
        ((handle (JoseProtoSpec.utf8 "iat")).map range)
        ((handle (JoseProtoSpec.utf8 "jti")).map range) ∧
      ∃ claims, JoseProtoSpec.ClaimsGrammar members claims :=
  JoseFieldsEffect.parse_claims_effect jsonImpl doc source members value handle range unique
    member found kind strings span r

end JoseFieldsRfc
