module

public import JoseProofs.Effect.VerifyCompact
import all FictionetProtoJose.Groups.indexed_IndexedParser_Insts_Fictionet_proto_joseJsonParseObjectIndexedObject_object
import all FictionetProtoJose.Groups.jwt_verify_jws
public import FictionetProtoJose.Groups.indexed_IndexedObject_Insts_Fictionet_proto_joseJsonJsonObject_member_loop
public import FictionetProtoJose.Groups.indexed_IndexedParser_Insts_Fictionet_proto_joseJsonParseObjectIndexedObject_object
public import FictionetProtoJose.Groups.indexed_JsonBase64_Insts_Fictionet_proto_joseCompactBase64Url_decode
public import FictionetProtoJose.Groups.indexed_object
public import FictionetProtoJose.Groups.jwt_verify_jws
import all FictionetProtoJose.Groups.uri_run_loop

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose JoseProtoSpec

namespace JoseCodec

/-- The caller's translated verifier returns the core reference verdict. -/
def VerifierAgreement {V : Type} (impl : jwt.VerifyEd25519 V) (equation : Equation) : Prop :=
  ∃ verify : Bytes → Bytes → Bytes → Bool, VerifyContract equation verify ∧
    ∀ (key : Array U8 32#usize) (message : Slice U8) (signature : Array U8 64#usize),
      impl.verify key message signature =
        ok (if verify key.val message.val signature.val then .Valid else .Invalid)

/-- `jwt.verify_jws` delegates directly to `jwt.verify_compact` with the shipped codec and parser. -/
theorem verify_jws_inv {V : Type} (VALUES : Usize) (verifier : jwt.VerifyEd25519 V)
    (wire expected : Slice U8) (key : Array U8 32#usize) (workspace : jwt.Workspace)
    (n : Usize) (final : jwt.Workspace) (back : jwt.Workspace → jwt.Workspace)
    (accepted : jwt.verify_jws VALUES verifier wire expected key workspace = ok (.Ok n, final, back)) :
    ∃ back1, jwt.verify_compact
      indexed.JsonBase64.Insts.Fictionet_proto_joseCompactBase64Url
      (indexed.IndexedParser.Insts.Fictionet_proto_joseJsonParseObjectIndexedObject VALUES)
      verifier wire expected key workspace = ok (.Ok n, final, back1) := by
  unfold jwt.verify_jws at accepted
  obtain ⟨⟨r, ws1, back1⟩, run, rest⟩ := JoseJwkRfc.bind_inv accepted
  simp at rest
  obtain ⟨rfl, rfl, _⟩ := rest
  exact ⟨back1, run⟩

/-- Forward direction of `jwt.verify_jws` from `jwt.verify_compact`. -/
theorem verify_jws_of_compact {V : Type} (VALUES : Usize) (verifier : jwt.VerifyEd25519 V)
    (wire expected : Slice U8) (key : Array U8 32#usize) (workspace : jwt.Workspace)
    (outcome : core.result.Result Usize fictionet_proto_jose.Error) (final : jwt.Workspace)
    (back1 : jwt.Workspace → jwt.Workspace)
    (run : jwt.verify_compact
      indexed.JsonBase64.Insts.Fictionet_proto_joseCompactBase64Url
      (indexed.IndexedParser.Insts.Fictionet_proto_joseJsonParseObjectIndexedObject VALUES)
      verifier wire expected key workspace = ok (outcome, final, back1)) :
    ∃ back, jwt.verify_jws VALUES verifier wire expected key workspace = ok (outcome, final, back) := by
  refine ⟨fun w => { back1 w with json_limits := workspace.json_limits }, ?_⟩
  unfold jwt.verify_jws
  rw [run]
  simp

/-- A JWS whose parsed protected header passes the type and algorithm
check reaches its verifier with the exact received signing bytes. -/
theorem translated_verify_jws_of_checked_header {V : Type}
    (impl : jwt.VerifyEd25519 V) (equation : Equation)
    (verifier : VerifierAgreement impl equation) (capacity : Usize)
    (encode64 : Bytes → Bytes)
    (decoder : Decodes64 indexed.JsonBase64.Insts.Fictionet_proto_joseCompactBase64Url encode64)
    (noDot : ∀ raw, dot ∉ encode64 raw)
    (header payload signature : Bytes) (wire expected : Slice U8)
    (key : Array U8 32#usize) (workspace : jwt.Workspace)
    (onWire : wire.val = compact encode64 header payload signature)
    (signatureSize : signature.length = 64)
    (headerFits : header.length ≤ workspace.header.val.length)
    (payloadFits : payload.length ≤ workspace.payload.val.length)
    (headerAccepted : ∀ bytes : Slice U8, bytes.val = header →
      ∃ parsed, indexed.object capacity bytes workspace.json_limits = ok (.Ok parsed) ∧
        jwt.check_header (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity)
          parsed bytes expected = ok (.Ok ())) :
    ∃ outcome final restore,
      jwt.verify_jws capacity impl wire expected key workspace = ok (outcome, final, restore) ∧
      ((∃ n, outcome = .Ok n) ↔ CryptoSpec.ed25519Verify
        equation.usesCofactor key.val (signingInput encode64 header payload) signature = true) := by
  obtain ⟨verify, coreAgreement, invoke⟩ := verifier
  obtain ⟨outcome, final, back1, hres⟩ :=
    JoseVerifyEffect.verify_compact_of_checked_header
      indexed.JsonBase64.Insts.Fictionet_proto_joseCompactBase64Url
      (indexed.IndexedParser.Insts.Fictionet_proto_joseJsonParseObjectIndexedObject capacity)
      impl equation verify coreAgreement invoke encode64 decoder noDot header payload signature
      wire expected key workspace onWire signatureSize headerFits payloadFits
      (fun bytes hb => by
        obtain ⟨parsed, hobj, hchk⟩ := headerAccepted bytes hb
        exact ⟨parsed, hobj, hchk⟩)
  obtain ⟨restore, hrun⟩ := verify_jws_of_compact capacity impl wire expected key workspace
    outcome final back1 hres.1
  exists outcome, final, restore
  exact ⟨hrun, hres.2⟩

/-- A typed JWS with an agreed JSON interpretation returns the core
reference verdict for its key, received signing input and signature. -/
theorem translated_verify_jws {V : Type} (impl : jwt.VerifyEd25519 V) (equation : Equation)
    (verifier : VerifierAgreement impl equation) (capacity : Usize)
    (encode64 : Bytes → Bytes)
    (decoder : Decodes64 indexed.JsonBase64.Insts.Fictionet_proto_joseCompactBase64Url encode64)
    (noDot : ∀ raw, dot ∉ encode64 raw)
    (header payload signature : Bytes) (wire expected : Slice U8)
    (key : Array U8 32#usize) (workspace : jwt.Workspace)
    (onWire : wire.val = compact encode64 header payload signature)
    (signatureSize : signature.length = 64)
    (headerFits : header.length ≤ workspace.header.val.length)
    (payloadFits : payload.length ≤ workspace.payload.val.length)
    (members : Object) (grammar : HeaderGrammar expected.val members)
    (parses : ∀ bytes : Slice U8, bytes.val = header →
      ∃ parsed values, indexed.object capacity bytes workspace.json_limits = ok (.Ok parsed) ∧
        JsonAgreement (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity)
          parsed bytes members values) :
    ∃ outcome final restore,
      jwt.verify_jws capacity impl wire expected key workspace = ok (outcome, final, restore) ∧
      ((∃ n, outcome = .Ok n) ↔ CryptoSpec.ed25519Verify
        equation.usesCofactor key.val (signingInput encode64 header payload) signature = true) := by
  apply translated_verify_jws_of_checked_header impl equation verifier capacity encode64 decoder noDot
    header payload signature wire expected key workspace onWire signatureSize headerFits payloadFits
  intro bytes meaning
  obtain ⟨parsed, values, read, agreement⟩ := parses bytes meaning
  exact ⟨parsed, read, (translated_check_header _ parsed bytes expected members values agreement).mpr grammar⟩

end JoseCodec
