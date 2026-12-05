module

public import FictionetProtoJose.Groups.jwt_Workspace
public import JoseProofs.Lemmas.CompactDecode
public import JoseProofs.Lemmas.HeaderCodec

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose JoseProtoSpec

namespace JoseCodec

/-- The caller's translated verifier returns the core reference verdict. -/
def VerifierAgreement {V : Type} (impl : jwt.VerifyEd25519 V) (equation : Equation) : Prop :=
  ∃ verify : Bytes → Bytes → Bytes → Bool, VerifyContract equation verify ∧
    ∀ (key : Array U8 32#usize) (message : Slice U8) (signature : Array U8 64#usize),
      impl.verify key message signature =
        ok (if verify key.val message.val signature.val then .Valid else .Invalid)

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
  obtain ⟨decoded, outHeader, outPayload, decodedRun, headerLen, _, rawSig, receivedSigning,
    headerVal, _, headerMemory, _⟩ :=
    translated_decode_compact _ encode64 decoder noDot header payload signature wire workspace.header
      workspace.payload onWire signatureSize headerFits payloadFits
  let headerRange : core.ops.range.RangeTo Usize := ⟨decoded.header_bytes⟩
  let signingRange : core.ops.range.RangeTo Usize := ⟨decoded.signing_end⟩
  obtain ⟨parsedHeader, getHeader, parsedHeaderVal, _⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec headerRange outHeader (by
      change decoded.header_bytes.val ≤ outHeader.val.length
      omega))
  have signingFits : decoded.signing_end.val ≤ wire.val.length := by
    have smaller : (signingInput encode64 header payload).length < wire.val.length := by
      rw [onWire]
      simp [compact]
    by_contra outside
    have n : wire.val.length ≤ decoded.signing_end.val := by omega
    rw [List.take_of_length_le n] at receivedSigning
    have len := congrArg List.length receivedSigning
    omega
  obtain ⟨signingBytes, getSigning, signingView, _⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec signingRange wire signingFits)
  have headerMeaning : parsedHeader.val = header := by
    change parsedHeader.val = outHeader.val.slice 0 decoded.header_bytes.val at parsedHeaderVal
    rw [parsedHeaderVal, List.slice, Nat.sub_zero, List.drop_zero, headerVal, headerLen, List.take_left]
  obtain ⟨parsed, getsObject, checks⟩ := headerAccepted parsedHeader headerMeaning
  have signingMeaning : signingBytes.val = signingInput encode64 header payload := by
    change signingBytes.val = wire.val.slice 0 decoded.signing_end.val at signingView
    simpa [signingView, List.slice] using receivedSigning
  have verified := invoke key signingBytes decoded.signature
  rw [rawSig, signingMeaning, coreAgreement _ _ _] at verified
  dsimp only [headerRange] at getHeader
  dsimp only [signingRange] at getSigning
  by_cases verdict : CryptoSpec.ed25519Verify equation.usesCofactor
      key.val (signingInput encode64 header payload) signature = true
  · refine ⟨.Ok decoded.payload_bytes, {workspace with header := outHeader, payload := outPayload},
      fun ws => {ws with json_limits := workspace.json_limits}, ?_, by simp [verdict]⟩
    simp [jwt.verify_jws, jwt.verify_compact,
      indexed.IndexedParser.Insts.Fictionet_proto_joseJsonParseObjectIndexedObject.object,
      decodedRun, getHeader, getsObject, checks, getSigning, verified, verdict,
      core.result.Result.Insts.CoreOpsTry.branch]
  · refine ⟨.Err .Signature, {workspace with header := outHeader, payload := outPayload},
      fun ws => {ws with json_limits := workspace.json_limits}, ?_, by simp [verdict]⟩
    simp [jwt.verify_jws, jwt.verify_compact,
      indexed.IndexedParser.Insts.Fictionet_proto_joseJsonParseObjectIndexedObject.object,
      decodedRun, getHeader, getsObject, checks, getSigning, verified, verdict,
      core.result.Result.Insts.CoreOpsTry.branch]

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
