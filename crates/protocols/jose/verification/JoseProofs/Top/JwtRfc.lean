module

public import JoseProofs.Effect.Jwt
public import JoseProofs.Top.VerifyRfc
public import JoseProofs.Top.ClaimsRfc

/-!
# The translated JWT verifier meets RFC 7519 §7.2

Stated over the RFC spec alone (`rfc/jose`):

* `verify_compact_jwt_rfc`: every JWT the translated `verify_compact_jwt`
  accepts meets RFC 7519 §7.2 signed JWT validation with every RFC-defined
  input fixed (`RfcEd25519SignedJwtValidation`, as erratum 8225 corrects
  §7.2) with the RFC 4648
  decoder that refuses nonzero pad bits, RFC 8259 for the header and the
  claims, duplicate refusal for both, the RFC 9864 §2.2 `alg` "Ed25519"
  verified by RFC 8032 §5.1.7, no supported extension, every
  `crit` choice, the RFC 3986 URI grammar for `StringOrURI`, the
  recipient's audience and clock, and no clock leeway. The payload length
  and claim spans it returns are those of the validated payload.

The decoder, the JSON parser and the verifier are described in the
statement by the RFC operations they implement, as in `JoseVerifyRfc` and
`JoseClaimsRfc`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose

namespace JoseJwtRfc

/-- RFC 7519 §7.2 (erratum 8225), RFC 7515 §§5.2 and 7.1, RFC 4648 §§3.5 and
5, RFC 8259, RFC 8032 §5.1.7, RFC 3986 §3. For a base64url decoder that
inverts RFC 7515 §2 base64url, never fails and returns only the octets it
read; a JSON parser whose every object is the RFC 8259 object `JoseObject`
reads from the same bytes, with unique names, and whose lookups, kinds,
spans, string comparisons and copies, array elements and number comparisons
are that object's; and an Ed25519 verifier that returns the RFC 8032
verdict: every JWT the translated `verify_compact_jwt` accepts meets signed
JWT validation, with no clock leeway. What it returns is that JWT's: the
first `payload_bytes` octets of the workspace payload are the JWS payload
RFC 7515 §5.2 validated, whose RFC 8259 object has the validated claims,
and the claim spans are the ones `parse_claims` reads from the parser's
object for that payload. -/
theorem verify_compact_jwt_rfc {B P O V : Type} (impl : compact.Base64Url B)
    (parser : json.ParseObject P O) (verifier : jwt.VerifyEd25519 V)
    (equation : JoseProtoSpec.Equation)
    (decodes : ∀ (text : Slice U8) (raw : Bytes) (output : Slice U8),
      text.val = JoseProtoSpec.base64url raw → raw.length ≤ output.val.length →
      ∃ n final, impl.decode text output = ok (.Ok n, final) ∧
        n.val = raw.length ∧ final.val = raw ++ output.val.drop n.val)
    (progress : ∀ text output : Slice U8, ∃ outcome final,
      impl.decode text output = ok (outcome, final))
    (decodesOnly : ∀ (text output final : Slice U8) (n : Usize),
      impl.decode text output = ok (.Ok n, final) →
      ∃ raw, text.val = JoseProtoSpec.base64url raw ∧ n.val = raw.length ∧
        raw.length ≤ output.val.length ∧ final.val = raw ++ output.val.drop n.val)
    (parses : ∀ (bytes : Slice U8) (limits : fictionet_proto_json.Limits) (doc : O),
      parser.object bytes limits = ok (.Ok doc) →
      ∃ (members : JoseProtoSpec.Object) (value : Usize → JoseProtoSpec.Value)
        (handle : Bytes → Option Usize) (range : Usize → json.Span),
        JoseProtoSpec.JoseObject bytes.val members ∧ JoseProtoSpec.NamesUnique members ∧
        (∀ fieldName : Slice U8,
          parser.JsonObjectInst.member doc bytes fieldName = ok (handle fieldName.val)) ∧
        (∀ fieldName : Bytes, (handle fieldName).map value = JoseProtoSpec.lookup fieldName members) ∧
        (∀ i, ∃ k : json.Kind, parser.JsonObjectInst.kind doc i = ok k ∧
          match value i with
          | .text _ => k = .String
          | .number _ => k = .Number
          | .texts _ => k = .Array
          | .bool _ => k ≠ .String ∧ k ≠ .Number
          | .other => k ≠ .String ∧ k ≠ .Number) ∧
        (∀ i, parser.JsonObjectInst.kind doc i = ok .Array →
          parser.JsonObjectInst.strings doc i =
            ok (match value i with | .texts _ => true | _ => false)) ∧
        (∀ i, parser.JsonObjectInst.span doc i = ok (range i)) ∧
        (∀ (i : Usize) (query : Slice U8), parser.JsonObjectInst.string_eq doc bytes i query =
          ok (decide (value i = .text query.val))) ∧
        (∀ (i : Usize) (query : Slice U8) (ss : List Bytes), value i = .texts ss →
          parser.JsonObjectInst.has_string doc bytes i query = ok true → query.val ∈ ss) ∧
        (∀ (i : Usize) (output final : Slice U8) (n : Usize),
          parser.JsonObjectInst.copy_text doc bytes i output = ok (.Ok n, final) →
          final.length = output.length ∧ n.val ≤ output.length ∧
            value i = .text (final.val.take n.val)) ∧
        (∀ i ss, value i = .texts ss → ∀ k : Usize, ∃ r,
          parser.JsonObjectInst.element doc i k = ok r ∧ r.map value = (ss[k.val]?).map .text) ∧
        (∀ (i : Usize) (q : Rat) (now : U64), value i = .number q →
          parser.JsonObjectInst.number_order doc bytes i now =
            ok (.Ok (if q < now.val then .Less else if q = now.val then .Equal else .Greater))))
    (verifies : ∀ (key : Array U8 32#usize) (message : Slice U8) (signature : Array U8 64#usize),
      verifier.verify key message signature =
        ok (if CryptoSpec.ed25519Verify equation.usesCofactor key.val message.val signature.val
          then .Valid else .Invalid))
    (wire expected : Slice U8) (key : Array U8 32#usize) (recipient : jwt.Recipient)
    (workspace : jwt.Workspace) (verified : jwt.VerifiedJwt) (final : jwt.Workspace)
    (back : jwt.Workspace → jwt.Workspace)
    (accepted : jwt.verify_compact_jwt impl parser verifier wire expected key recipient workspace =
      ok (.Ok verified, final, back))
    (critical : JoseProtoSpec.CriticalChoice) :
    ∃ claims, JoseProtoSpec.RfcEd25519SignedJwtValidation .reject .reject .reject (fun _ => False)
      critical equation key.val recipient.audience.val (recipient.now.val : Rat) 0 0 wire.val
      claims ∧
      ∃ (payload : Slice U8) (doc : O) (members : JoseProtoSpec.Object),
        payload.val = final.payload.val.take verified.payload_bytes.val ∧
        JoseProtoSpec.RfcEd25519CompactValidation .reject .reject (fun _ => False) critical
          equation key.val wire.val payload.val ∧
        parser.object payload final.json_limits = ok (.Ok doc) ∧
        JoseProtoSpec.JoseObject payload.val members ∧ JoseProtoSpec.ClaimsGrammar members claims ∧
        jwt.parse_claims parser.JsonObjectInst doc payload = ok (.Ok verified.claims) :=
  verify_compact_jwt_effect impl parser verifier equation decodes progress decodesOnly parses
    verifies wire expected key recipient workspace verified final back accepted critical

end JoseJwtRfc
