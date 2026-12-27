module

public import JoseProofs.Effect.Public
public import JoseProofs.Top.JwtRfc

/-!
# The public JOSE functions meet the RFCs

`verify_jws`, `verify_jwt`, `decode_jwk` and `decode_public_jwk` run the
generic functions with the shipped base64url codec (`JsonBase64`, proved in
`JoseBase64Instance` from `crates/protocols/json`'s RFC 4648 theorems) and the
shipped JSON parser (`IndexedParser`, proved in `JoseIndexedParser` from
`crates/protocols/json`'s RFC 8259 theorems). The only thing left to the caller is
what the crate does not contain: the Ed25519 verifier, which the statements
describe by RFC 8032 §5.1.7.

* `verify_jws_rfc`: every JWS `verify_jws` accepts meets RFC 7515 §5.2
  compact validation with every RFC-defined input fixed
  (`RfcEd25519CompactValidation`), and the payload it returns is the
  validated one.
* `verify_jwt_rfc`: every JWT `verify_jwt` accepts meets RFC 7519 §7.2
  signed JWT validation (`RfcEd25519SignedJwtValidation`), and the payload
  and claim spans it returns are the validated JWT's.
* `decode_jwk_rfc`, `decode_public_jwk_rfc`: every key they return is read
  from the RFC 8259 object of the input and meets JWK validation with
  every RFC-defined input fixed (`RfcJwkValidation`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose JoseIndexedParser

namespace JosePublicRfc

/-- The header form of the parser hypothesis, from `indexed_parses`. -/
theorem header_parses {VALUES : Usize} (bytes : Slice U8) (limits : fictionet_proto_json.Limits)
    (doc : indexed.IndexedObject VALUES)
    (parsed : (parser VALUES).object bytes limits = ok (.Ok doc)) :
    ∃ (members : JoseProtoSpec.Object) (value : Usize → JoseProtoSpec.Value),
      JoseProtoSpec.JoseObject bytes.val members ∧ JoseProtoSpec.NamesUnique members ∧
      (∀ fieldName : Slice U8, ∃ found : Option Usize,
        (parser VALUES).JsonObjectInst.member doc bytes fieldName = ok found ∧
          found.map value = JoseProtoSpec.lookup fieldName.val members) ∧
      (∀ (i : Usize) (query : Slice U8), (parser VALUES).JsonObjectInst.string_eq doc bytes i query =
        ok (decide (value i = .text query.val))) := by
  obtain ⟨ip⟩ := indexed_parses bytes limits doc parsed
  exists ip.members, ip.value
  exact ⟨ip.object, ip.unique, fun f => ⟨_, ip.member f, ip.found _⟩, ip.stringEq⟩

/-- Existential form of `indexed_parses` for `verify_compact_jwt_rfc`. -/
private theorem indexed_parses_exists {VALUES : Usize} (bytes : Slice U8)
    (limits : fictionet_proto_json.Limits) (doc : indexed.IndexedObject VALUES)
    (parsed : (parser VALUES).object bytes limits = ok (.Ok doc)) :
    ∃ (members : JoseProtoSpec.Object) (value : Usize → JoseProtoSpec.Value)
      (handle : Bytes → Option Usize) (range : Usize → json.Span),
      JoseProtoSpec.JoseObject bytes.val members ∧ JoseProtoSpec.NamesUnique members ∧
      (∀ fieldName : Slice U8,
        (parser VALUES).JsonObjectInst.member doc bytes fieldName = ok (handle fieldName.val)) ∧
      (∀ fieldName : Bytes, (handle fieldName).map value = JoseProtoSpec.lookup fieldName members) ∧
      (∀ i, ∃ k : json.Kind, (parser VALUES).JsonObjectInst.kind doc i = ok k ∧
        match value i with
        | .text _ => k = .String
        | .number _ => k = .Number
        | .texts _ => k = .Array
        | .bool _ => k ≠ .String ∧ k ≠ .Number
        | .other => k ≠ .String ∧ k ≠ .Number) ∧
      (∀ i, (parser VALUES).JsonObjectInst.kind doc i = ok .Array →
        (parser VALUES).JsonObjectInst.strings doc i =
          ok (match value i with | .texts _ => true | _ => false)) ∧
      (∀ i, (parser VALUES).JsonObjectInst.span doc i = ok (range i)) ∧
      (∀ (i : Usize) (query : Slice U8), (parser VALUES).JsonObjectInst.string_eq doc bytes i query =
        ok (decide (value i = .text query.val))) ∧
      (∀ (i : Usize) (query : Slice U8) (ss : List Bytes), value i = .texts ss →
        (parser VALUES).JsonObjectInst.has_string doc bytes i query = ok true → query.val ∈ ss) ∧
      (∀ (i : Usize) (output final : Slice U8) (n : Usize),
        (parser VALUES).JsonObjectInst.copy_text doc bytes i output = ok (.Ok n, final) →
        final.length = output.length ∧ n.val ≤ output.length ∧
          value i = .text (final.val.take n.val)) ∧
      (∀ i ss, value i = .texts ss → ∀ k : Usize, ∃ r,
        (parser VALUES).JsonObjectInst.element doc i k = ok r ∧ r.map value = (ss[k.val]?).map .text) ∧
      (∀ (i : Usize) (q : Rat) (now : U64), value i = .number q →
        (parser VALUES).JsonObjectInst.number_order doc bytes i now =
          ok (.Ok (if q < now.val then .Less else if q = now.val then .Equal else .Greater))) := by
  obtain ⟨ip⟩ := indexed_parses bytes limits doc parsed
  exists ip.members, ip.value, ip.handle, ip.range
  refine ⟨ip.object, ip.unique, ip.member, ?_⟩
  refine ⟨ip.found, ip.kind, ip.strings, ?_⟩
  refine ⟨ip.span, ip.stringEq, ip.hasString, ?_⟩
  exact ⟨ip.copyText, ip.element, ip.numberOrder⟩

/-- RFC 7515 §5.2 and §7.1; RFC 4648 §§3.5 and 5; RFC 8259; RFC 9864 §2.2;
RFC 8032 §5.1.7. For an Ed25519 verifier that returns the RFC 8032 verdict,
every JWS the shipped `verify_jws` accepts meets RFC 7515 §5.2 compact
validation with every RFC-defined input fixed, no supported extension and
every `crit` choice, and the payload it returns is the validated payload. -/
theorem verify_jws_rfc {V : Type} (VALUES : Usize) (verifier : jwt.VerifyEd25519 V)
    (equation : JoseProtoSpec.Equation)
    (verifies : ∀ (key : Array U8 32#usize) (message : Slice U8) (signature : Array U8 64#usize),
      verifier.verify key message signature =
        ok (if CryptoSpec.ed25519Verify equation.usesCofactor key.val message.val signature.val
          then .Valid else .Invalid))
    (wire expected : Slice U8) (key : Array U8 32#usize) (workspace : jwt.Workspace)
    (n : Usize) (final : jwt.Workspace) (back : jwt.Workspace → jwt.Workspace)
    (accepted : jwt.verify_jws VALUES verifier wire expected key workspace = ok (.Ok n, final, back))
    (critical : JoseProtoSpec.CriticalChoice) :
    JoseProtoSpec.RfcEd25519CompactValidation .reject .reject (fun _ => False) critical equation
      key.val wire.val (final.payload.val.take n.val) := by
  obtain ⟨back1, run⟩ := JoseCodec.verify_jws_inv VALUES verifier wire expected key workspace n
    final back accepted
  exact JoseVerifyRfc.verify_compact_rfc JoseBase64Instance.codec (parser VALUES) verifier equation
    JoseBase64Instance.decodes JoseBase64Instance.progress JoseBase64Instance.decodes_only
    header_parses verifies wire expected key workspace n final back1 run critical

/-- RFC 7519 §7.2 (erratum 8225), RFC 7515 §§5.2 and 7.1, RFC 4648 §§3.5 and
5, RFC 8259, RFC 9864 §2.2, RFC 8032 §5.1.7, RFC 3986 §3. For an Ed25519
verifier that returns the RFC 8032 verdict, every JWT the shipped
`verify_jwt` accepts meets signed JWT validation with every RFC-defined
input fixed, the recipient's audience and clock and no clock leeway; the
first `payload_bytes` octets of the workspace payload are the validated JWS
payload, whose RFC 8259 object has the validated claims, and the claim
spans are the ones `parse_claims` reads from the parser's object for that
payload. -/
theorem verify_jwt_rfc {V : Type} (VALUES : Usize) (verifier : jwt.VerifyEd25519 V)
    (equation : JoseProtoSpec.Equation)
    (verifies : ∀ (key : Array U8 32#usize) (message : Slice U8) (signature : Array U8 64#usize),
      verifier.verify key message signature =
        ok (if CryptoSpec.ed25519Verify equation.usesCofactor key.val message.val signature.val
          then .Valid else .Invalid))
    (wire expected : Slice U8) (key : Array U8 32#usize) (recipient : jwt.Recipient)
    (workspace : jwt.Workspace) (verified : jwt.VerifiedJwt) (final : jwt.Workspace)
    (back : jwt.Workspace → jwt.Workspace)
    (accepted : jwt.verify_jwt VALUES verifier wire expected key recipient workspace =
      ok (.Ok verified, final, back))
    (critical : JoseProtoSpec.CriticalChoice) :
    ∃ claims, JoseProtoSpec.RfcEd25519SignedJwtValidation .reject .reject .reject (fun _ => False)
      critical equation key.val recipient.audience.val (recipient.now.val : Rat) 0 0 wire.val
      claims ∧
      ∃ (payload : Slice U8) (doc : indexed.IndexedObject VALUES) (members : JoseProtoSpec.Object),
        payload.val = final.payload.val.take verified.payload_bytes.val ∧
        JoseProtoSpec.RfcEd25519CompactValidation .reject .reject (fun _ => False) critical
          equation key.val wire.val payload.val ∧
        indexed.object VALUES payload final.json_limits = ok (.Ok doc) ∧
        JoseProtoSpec.JoseObject payload.val members ∧ JoseProtoSpec.ClaimsGrammar members claims ∧
        jwt.parse_claims (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject VALUES) doc
          payload = ok (.Ok verified.claims) := by
  obtain ⟨back1, run⟩ := JosePublicEffect.verify_jwt_inv VALUES verifier wire expected key recipient
    workspace verified final back accepted
  obtain ⟨claims, hval, rest⟩ :=
    JoseJwtRfc.verify_compact_jwt_rfc JoseBase64Instance.codec (parser VALUES) verifier equation
      JoseBase64Instance.decodes JoseBase64Instance.progress JoseBase64Instance.decodes_only
      indexed_parses_exists verifies wire expected key recipient workspace verified final back1 run
      critical
  obtain ⟨payload, doc, members, rest2⟩ := rest
  obtain ⟨hp, hcomp, hobj, rest3⟩ := rest2
  rw [parser, JoseIndexedObject.indexed_parser_object_eq] at hobj
  refine ⟨claims, hval, ?_⟩
  refine ⟨payload, doc, members, ?_⟩
  exact ⟨hp, hcomp, hobj, rest3⟩

/-- RFC 7517 §§4 and 4.3, RFC 8037 §2, RFC 7515 §2, RFC 8259. Every key the
shipped `decode_jwk` returns is read from the RFC 8259 object of its input,
and that object meets JWK validation with every RFC-defined input fixed and
duplicate refusal: an Ed25519 OKP key whose `x`, and `d` when present, are
the base64url of its 32-octet public key and seed. -/
theorem decode_jwk_rfc (VALUES : Usize) (source : Slice U8) (limits : fictionet_proto_json.Limits)
    (key : jwk.Jwk) (accepted : jwk.decode_jwk VALUES source limits = ok (.Ok key)) :
    ∃ members, JoseProtoSpec.JoseObject source.val members ∧
      JoseProtoSpec.RfcJwkValidation .reject members key.public.x.val (key.d.map (·.val)) := by
  obtain ⟨doc, run, rest⟩ := JosePublicEffect.decode_jwk_inv VALUES source limits key accepted
  rw [← JoseIndexedObject.indexed_parser_object_eq] at run
  obtain ⟨ip⟩ := indexed_parses source limits doc run
  exact ⟨ip.members, ip.object, JoseJwkRfc.key_members_rfc JoseBase64Instance.codec
    (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject VALUES) doc source ip.members
    ip.value ip.handle ip.unique ip.member ip.found ip.stringEq ip.copyText
    JoseBase64Instance.decodes_only key rest⟩

/-- RFC 7517 §§4 and 4.3, RFC 8037 §2, RFC 7515 §2, RFC 8259. Every key the
shipped `decode_public_jwk` returns is read from the RFC 8259 object of its
input, and that object meets JWK validation with every RFC-defined input
fixed, duplicate refusal and no private seed. -/
theorem decode_public_jwk_rfc (VALUES : Usize) (source : Slice U8)
    (limits : fictionet_proto_json.Limits) (key : jwk.PublicJwk)
    (accepted : jwk.decode_public_jwk VALUES source limits = ok (.Ok key)) :
    ∃ members, JoseProtoSpec.JoseObject source.val members ∧
      JoseProtoSpec.RfcJwkValidation .reject members key.x.val none := by
  obtain ⟨doc, run, rest⟩ := JosePublicEffect.decode_public_jwk_inv VALUES source limits key accepted
  rw [← JoseIndexedObject.indexed_parser_object_eq] at run
  obtain ⟨ip⟩ := indexed_parses source limits doc run
  exact ⟨ip.members, ip.object, JoseJwkRfc.public_key_members_rfc JoseBase64Instance.codec
    (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject VALUES) doc source ip.members
    ip.value ip.handle ip.unique ip.member ip.found ip.stringEq ip.copyText
    JoseBase64Instance.decodes_only key rest⟩

end JosePublicRfc
