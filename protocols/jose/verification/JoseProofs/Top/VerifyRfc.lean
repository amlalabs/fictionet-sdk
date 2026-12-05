module

public import JoseProofs.Effect.VerifyCodec
public import JoseProofs.Top.JwkRfc
public import Jose.Witnesses.Fixtures

/-!
# The translated compact JWS verifier meets RFC 7515 §5.2

Stated over the RFC spec alone (`rfc/jose`). `verify_compact` decodes a
compact JWS with a base64url decoder, parses its protected header with a
JSON parser, checks the header and verifies the Ed25519 signature. The
statement describes each part by the RFC: the decoder by the RFC 7515 §2
encoding it inverts, the parser by the RFC 8259 object it reads
(`JoseObject`, with the names after escape processing), and the verifier by
RFC 8032 §5.1.7 (`CryptoSpec.ed25519Verify`).

* `verify_compact_rfc`: every JWS `verify_compact` accepts meets RFC 7515
  §5.2 compact validation with every RFC-defined input fixed
  (`RfcEd25519CompactValidation`): the RFC 4648 decoder that refuses
  nonzero pad bits, the RFC 8259 header object, duplicate refusal, and the
  RFC 9864 §2.2 `alg` "Ed25519" verified by RFC 8032 §5.1.7; with no
  supported extension and every `crit` choice. The payload it returns is
  the validated payload.
-/

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose

namespace JoseVerifyRfc

open JoseCodec JoseProtoSpec JoseJwkRfc JoseProtoSpec.Satisfiable JoseVerifyEffect

/-- RFC 7515 §5.2 and §7.1; RFC 4648 §§3.5 and 5; RFC 8259; RFC 8032 §5.1.7.
For a base64url decoder that inverts RFC 7515 §2 base64url, never fails and
returns only the octets it read; a JSON parser whose every object is the
RFC 8259 object `JoseObject` reads from the same bytes, with unique names,
and whose lookups and string comparisons are that object's; and an Ed25519
verifier that returns the RFC 8032 verdict: every JWS the translated
`verify_compact` accepts meets RFC 7515 §5.2 compact validation, and the
payload it returns is the validated payload. -/
theorem verify_compact_rfc {B P O V : Type} (impl : compact.Base64Url B)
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
      ∃ (members : JoseProtoSpec.Object) (value : Usize → JoseProtoSpec.Value),
        JoseProtoSpec.JoseObject bytes.val members ∧ JoseProtoSpec.NamesUnique members ∧
        (∀ fieldName : Slice U8, ∃ found : Option Usize,
          parser.JsonObjectInst.member doc bytes fieldName = ok found ∧
            found.map value = JoseProtoSpec.lookup fieldName.val members) ∧
        (∀ (i : Usize) (query : Slice U8), parser.JsonObjectInst.string_eq doc bytes i query =
          ok (decide (value i = .text query.val))))
    (verifies : ∀ (key : Array U8 32#usize) (message : Slice U8) (signature : Array U8 64#usize),
      verifier.verify key message signature =
        ok (if CryptoSpec.ed25519Verify equation.usesCofactor key.val message.val signature.val
          then .Valid else .Invalid))
    (wire expected : Slice U8) (key : Array U8 32#usize) (workspace : jwt.Workspace)
    (n : Usize) (final : jwt.Workspace) (back : jwt.Workspace → jwt.Workspace)
    (accepted : jwt.verify_compact impl parser verifier wire expected key workspace =
      ok (.Ok n, final, back))
    (critical : JoseProtoSpec.CriticalChoice) :
    JoseProtoSpec.RfcEd25519CompactValidation .reject .reject (fun _ => False) critical equation
      key.val wire.val (final.payload.val.take n.val) := by
  unfold JoseProtoSpec.RfcEd25519CompactValidation JoseProtoSpec.ed25519FullyValidate
  obtain ⟨vf⟩ := verify_compact_facts_effect impl parser verifier equation decodes progress
    decodesOnly parses verifies wire expected key workspace n final back accepted
  rw [vf.payloadMeaning]
  exists base64url vf.h, base64url vf.p, base64url vf.s, vf.h, vf.s, vf.members, vf.members
  refine ⟨base64url_no_dot vf.h, base64url_no_dot vf.p, base64url_no_dot vf.s, ?_⟩
  refine ⟨?_, decode64_base64url vf.h, vf.object, ?_⟩
  · rw [vf.onWire]
    simp [compact, signingInput]
  · refine ⟨profile_resolves_unique vf.unique, header_refines vf.grammar, ?_, ?_⟩
    · have crit := vf.grammar.crit
      cases critical <;> simp [CriticalChoice.Holds, CriticalProducer, crit]
    · refine ⟨decode64_base64url vf.p, decode64_base64url vf.s, vf.grammar.alg, ?_⟩
      simpa [signingInput] using vf.valid

/-- What an accepted `verify_compact` read: the compact serialization of a
header, payload and 64-octet signature, the header's RFC 8259 object and
its checks, and the RFC 8032 verdict; the returned payload is the one read. -/
theorem verify_compact_facts {B P O V : Type} (impl : compact.Base64Url B)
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
      ∃ (members : JoseProtoSpec.Object) (value : Usize → JoseProtoSpec.Value),
        JoseProtoSpec.JoseObject bytes.val members ∧ JoseProtoSpec.NamesUnique members ∧
        (∀ fieldName : Slice U8, ∃ found : Option Usize,
          parser.JsonObjectInst.member doc bytes fieldName = ok found ∧
            found.map value = JoseProtoSpec.lookup fieldName.val members) ∧
        (∀ (i : Usize) (query : Slice U8), parser.JsonObjectInst.string_eq doc bytes i query =
          ok (decide (value i = .text query.val))))
    (verifies : ∀ (key : Array U8 32#usize) (message : Slice U8) (signature : Array U8 64#usize),
      verifier.verify key message signature =
        ok (if CryptoSpec.ed25519Verify equation.usesCofactor key.val message.val signature.val
          then .Valid else .Invalid))
    (wire expected : Slice U8) (key : Array U8 32#usize) (workspace : jwt.Workspace)
    (n : Usize) (final : jwt.Workspace) (back : jwt.Workspace → jwt.Workspace)
    (accepted : jwt.verify_compact impl parser verifier wire expected key workspace =
      ok (.Ok n, final, back)) :
    Nonempty (VerifyCompactFacts equation wire expected key workspace n final) :=
  verify_compact_facts_effect impl parser verifier equation decodes progress decodesOnly parses
    verifies wire expected key workspace n final back accepted

/-- A canonically encoded JWS whose header the parser accepts and checks,
signed with a signature the verifier accepts, is accepted. -/
theorem verify_compact_accepts {B P O V : Type} (impl : compact.Base64Url B)
    (parser : json.ParseObject P O) (verifier : jwt.VerifyEd25519 V)
    (equation : Equation) (decodes : Decodes64 impl base64url)
    (verifies : ∀ (key : Array U8 32#usize) (message : Slice U8) (signature : Array U8 64#usize),
      verifier.verify key message signature =
        ok (if CryptoSpec.ed25519Verify equation.usesCofactor key.val message.val signature.val
          then .Valid else .Invalid))
    (header payload signature : Bytes) (wire expected : Slice U8)
    (key : Array U8 32#usize) (workspace : jwt.Workspace)
    (onWire : wire.val = compact base64url header payload signature)
    (signatureSize : signature.length = 64)
    (headerFits : header.length ≤ workspace.header.val.length)
    (payloadFits : payload.length ≤ workspace.payload.val.length)
    (headerAccepted : ∀ bytes : Slice U8, bytes.val = header →
      ∃ doc, parser.object bytes workspace.json_limits = ok (.Ok doc) ∧
        jwt.check_header parser.JsonObjectInst doc bytes expected = ok (.Ok ()))
    (valid : CryptoSpec.ed25519Verify equation.usesCofactor key.val
      (signingInput base64url header payload) signature = true) :
    ∃ n final back, jwt.verify_compact impl parser verifier wire expected key workspace =
      ok (.Ok n, final, back) :=
  verify_compact_accepts_effect impl parser verifier equation decodes verifies header payload
    signature wire expected key workspace onWire signatureSize headerFits payloadFits headerAccepted
    valid

end JoseVerifyRfc
