module

public import JoseProofs.Lemmas.IndexedParser
public import JoseProofs.Lemmas.Base64Instance
public import JoseProofs.Top.JwtRfc

/-!
# The public JOSE functions meet the RFCs

`verify_jws`, `verify_jwt`, `decode_jwk` and `decode_public_jwk` run the
generic functions with the shipped base64url codec (`JsonBase64`, proved in
`JoseBase64Instance` from `protocols/json`'s RFC 4648 theorems) and the
shipped JSON parser (`IndexedParser`, proved in `JoseIndexedParser` from
`protocols/json`'s RFC 8259 theorems). The only thing left to the caller is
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
  obtain ⟨members, value, handle, _, object, unique, member, found, _, _, _, string, _⟩ :=
    indexed_parses bytes limits doc parsed
  exact ⟨members, value, object, unique, fun f => ⟨_, member f, found _⟩, string⟩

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
  unfold jwt.verify_jws at accepted
  obtain ⟨⟨r, ws1, back1⟩, run, rest⟩ := JoseIndexedObject.bind_inv accepted
  simp at rest
  obtain ⟨rfl, rfl, _⟩ := rest
  exact JoseVerifyRfc.verify_compact_rfc JoseBase64Instance.codec (parser VALUES) verifier equation
    JoseBase64Instance.decodes JoseBase64Instance.progress JoseBase64Instance.decodes_only
    header_parses verifies wire expected key workspace n ws1 back1 run critical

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
  unfold jwt.verify_jwt at accepted
  obtain ⟨⟨r, ws1, back1⟩, run, rest⟩ := JoseIndexedObject.bind_inv accepted
  simp at rest
  obtain ⟨rfl, rfl, _⟩ := rest
  exact JoseJwtRfc.verify_compact_jwt_rfc JoseBase64Instance.codec (parser VALUES) verifier equation
    JoseBase64Instance.decodes JoseBase64Instance.progress JoseBase64Instance.decodes_only
    indexed_parses verifies wire expected key recipient workspace verified ws1 back1 run critical

/-- RFC 7517 §§4 and 4.3, RFC 8037 §2, RFC 7515 §2, RFC 8259. Every key the
shipped `decode_jwk` returns is read from the RFC 8259 object of its input,
and that object meets JWK validation with every RFC-defined input fixed and
duplicate refusal: an Ed25519 OKP key whose `x`, and `d` when present, are
the base64url of its 32-octet public key and seed. -/
theorem decode_jwk_rfc (VALUES : Usize) (source : Slice U8) (limits : fictionet_proto_json.Limits)
    (key : jwk.Jwk) (accepted : jwk.decode_jwk VALUES source limits = ok (.Ok key)) :
    ∃ members, JoseProtoSpec.JoseObject source.val members ∧
      JoseProtoSpec.RfcJwkValidation .reject members key.public.x.val (key.d.map (·.val)) := by
  unfold jwk.decode_jwk at accepted
  obtain ⟨r, run, rest⟩ := JoseIndexedObject.bind_inv accepted
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
  | Ok doc =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at rest
  obtain ⟨members, value, handle, _, object, unique, member, found, _, _, _, string, _, copies, _⟩ :=
    indexed_parses source limits doc run
  exact ⟨members, object, JoseJwkRfc.key_members_rfc JoseBase64Instance.codec
    (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject VALUES) doc source members value
    handle unique member found string copies JoseBase64Instance.decodes_only key rest⟩

/-- RFC 7517 §§4 and 4.3, RFC 8037 §2, RFC 7515 §2, RFC 8259. Every key the
shipped `decode_public_jwk` returns is read from the RFC 8259 object of its
input, and that object meets JWK validation with every RFC-defined input
fixed, duplicate refusal and no private seed. -/
theorem decode_public_jwk_rfc (VALUES : Usize) (source : Slice U8)
    (limits : fictionet_proto_json.Limits) (key : jwk.PublicJwk)
    (accepted : jwk.decode_public_jwk VALUES source limits = ok (.Ok key)) :
    ∃ members, JoseProtoSpec.JoseObject source.val members ∧
      JoseProtoSpec.RfcJwkValidation .reject members key.x.val none := by
  unfold jwk.decode_public_jwk at accepted
  obtain ⟨r, run, rest⟩ := JoseIndexedObject.bind_inv accepted
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
  | Ok doc =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at rest
  obtain ⟨members, value, handle, _, object, unique, member, found, _, _, _, string, _, copies, _⟩ :=
    indexed_parses source limits doc run
  exact ⟨members, object, JoseJwkRfc.public_key_members_rfc JoseBase64Instance.codec
    (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject VALUES) doc source members value
    handle unique member found string copies JoseBase64Instance.decodes_only key rest⟩

end JosePublicRfc
