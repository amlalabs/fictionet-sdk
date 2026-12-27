module

public import JoseProofs.Effect.Claims
public import JoseProofs.Top.FieldsRfc
public import JoseProofs.Top.UriRfc

/-!
# The translated claim validation meets RFC 7519

Stated over the RFC spec alone (`rfc/jose`, `JoseProtoSpec`):

* `validate_claims_rfc`: every claims object the translated
  `validate_claims` accepts meets the RFC 7519 §4.1 grammar
  (`ClaimsGrammar`) and the recipient's RFC 7519 §§4.1.1–4.1.5 checks
  (`ClaimsValid`) with the RFC 3986 URI grammar for `StringOrURI`: `iss`,
  `sub` and every `aud` value are `StringOrURI`, a present `aud` names the
  recipient, the current time is before `exp` and at or after `nbf`.

As in `JoseFieldsRfc`, the JSON object the Rust reads through its
`JsonObject` trait is described by the RFC's `Object` and a map from the
trait's handles to RFC `Value`s.
-/

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose JoseProtoSpec

namespace JoseClaimsRfc

theorem audience_uris_sound {J : Type} (jsonImpl : json.JsonObject J) (doc : J)
    (source : Slice U8) (value : Usize → Value) (handle : Bytes → Option Usize)
    (member : ∀ fieldName : Slice U8, jsonImpl.member doc source fieldName = ok (handle fieldName.val))
    (kind : ∀ i, ∃ k : json.Kind, jsonImpl.kind doc i = ok k ∧
      match value i with
      | .text _ => k = .String
      | .number _ => k = .Number
      | .texts _ => k = .Array
      | .bool _ => k ≠ .String ∧ k ≠ .Number
      | .other => k ≠ .String ∧ k ≠ .Number)
    (copies : ∀ (i : Usize) (output final : Slice U8) (n : Usize),
      jsonImpl.copy_text doc source i output = ok (.Ok n, final) →
      final.length = output.length ∧ n.val ≤ output.length ∧ value i = .text (final.val.take n.val))
    (elements : ∀ i ss, value i = .texts ss → ∀ k : Usize, ∃ r, jsonImpl.element doc i k = ok r ∧
      r.map value = (ss[k.val]?).map .text)
    (text text' : Slice U8)
    (h : jwt.audience_uris jsonImpl doc source text = ok (.Ok (), text')) :
    ∀ i, handle (utf8 "aud") = some i →
      (∀ t, value i = .text t → StringOrURI Uri3986 t) ∧
      (∀ ss, value i = .texts ss → ∀ t ∈ ss, StringOrURI Uri3986 t) :=
  audience_uris_sound_eff jsonImpl doc source value handle member kind copies elements
    text text' h

/-- RFC 7519 §§2, 4 and 4.1.1–4.1.7, RFC 3986 §3. For a JSON object view
whose member lookups, kinds, spans, string comparisons and copies, array
elements and number comparisons are those of the RFC object `members`,
which has unique names, every claims object the translated
`validate_claims` accepts meets the RFC 7519 claims grammar and the
recipient's checks: `iss`, `sub` and every `aud` value are `StringOrURI`
under the RFC 3986 `URI` grammar, a present `aud` names the recipient, and
the recipient's clock is before `exp` and at or after `nbf`, with no
leeway. -/
theorem validate_claims_rfc {J : Type} (jsonImpl : json.JsonObject J) (doc : J)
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
    (span : ∀ i, jsonImpl.span doc i = ok (range i))
    (string : ∀ (i : Usize) (query : Slice U8),
      jsonImpl.string_eq doc source i query = ok (decide (value i = .text query.val)))
    (hasString : ∀ (i : Usize) (query : Slice U8) (ss : List Bytes), value i = .texts ss →
      jsonImpl.has_string doc source i query = ok true → query.val ∈ ss)
    (copies : ∀ (i : Usize) (output final : Slice U8) (n : Usize),
      jsonImpl.copy_text doc source i output = ok (.Ok n, final) →
      final.length = output.length ∧ n.val ≤ output.length ∧ value i = .text (final.val.take n.val))
    (elements : ∀ i ss, value i = .texts ss → ∀ k : Usize, ∃ r, jsonImpl.element doc i k = ok r ∧
      r.map value = (ss[k.val]?).map .text)
    (orders : ∀ (i : Usize) (q : Rat) (now : U64), value i = .number q →
      jsonImpl.number_order doc source i now =
        ok (.Ok (if q < now.val then .Less else if q = now.val then .Equal else .Greater)))
    (recipient : jwt.Recipient) (text : Slice U8) (r : jwt.RegisteredClaims) (text' : Slice U8)
    (accepted : jwt.validate_claims jsonImpl doc source recipient text = ok (.Ok r, text')) :
    ∃ claims, JoseProtoSpec.ClaimsGrammar members claims ∧
      JoseProtoSpec.ClaimsValid JoseProtoSpec.Uri3986 recipient.audience.val
        (recipient.now.val : Rat) claims :=
  validate_claims_effect jsonImpl doc source members value handle range unique member found kind
    strings span string hasString copies elements orders recipient text r text' accepted

/-- RFC 7519 §§4.1.4–4.1.5 allow a recipient a small leeway for clock skew;
the translated `validate_claims` allows none. Under the hypotheses of
`validate_claims_rfc`, every claims object it accepts meets the claims
grammar and the recipient checks with zero leeway for `exp` and `nbf`. -/
theorem validate_claims_leeway_rfc {J : Type} (jsonImpl : json.JsonObject J) (doc : J)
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
    (span : ∀ i, jsonImpl.span doc i = ok (range i))
    (string : ∀ (i : Usize) (query : Slice U8),
      jsonImpl.string_eq doc source i query = ok (decide (value i = .text query.val)))
    (hasString : ∀ (i : Usize) (query : Slice U8) (ss : List Bytes), value i = .texts ss →
      jsonImpl.has_string doc source i query = ok true → query.val ∈ ss)
    (copies : ∀ (i : Usize) (output final : Slice U8) (n : Usize),
      jsonImpl.copy_text doc source i output = ok (.Ok n, final) →
      final.length = output.length ∧ n.val ≤ output.length ∧ value i = .text (final.val.take n.val))
    (elements : ∀ i ss, value i = .texts ss → ∀ k : Usize, ∃ r, jsonImpl.element doc i k = ok r ∧
      r.map value = (ss[k.val]?).map .text)
    (orders : ∀ (i : Usize) (q : Rat) (now : U64), value i = .number q →
      jsonImpl.number_order doc source i now =
        ok (.Ok (if q < now.val then .Less else if q = now.val then .Equal else .Greater)))
    (recipient : jwt.Recipient) (text : Slice U8) (r : jwt.RegisteredClaims) (text' : Slice U8)
    (accepted : jwt.validate_claims jsonImpl doc source recipient text = ok (.Ok r, text')) :
    ∃ claims, JoseProtoSpec.ClaimsGrammar members claims ∧
      JoseProtoSpec.ClaimsValidWithLeeway JoseProtoSpec.Uri3986 recipient.audience.val
        (recipient.now.val : Rat) 0 0 claims := by
  obtain ⟨claims, grammar, valid⟩ := validate_claims_rfc jsonImpl doc source members value handle
    range unique member found kind strings span string hasString copies elements orders recipient
    text r text' accepted
  exact ⟨claims, grammar, claims_valid_zero_leeway valid⟩

end JoseClaimsRfc
