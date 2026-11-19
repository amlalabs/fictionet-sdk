module

public import JoseSnapshotChains
public import JoseJsonTotal

@[expose] public section

namespace JoseCodec

open Aeneas Aeneas.Std Result fictionet_proto_jose
open fictionet_proto_json (Node)
open JoseIndexedAgreement (nodeAt translated_node read_quoted_interior quotedInterior)
open indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject

theorem snapshot_member_returns {capacity : Usize} {source query : Slice U8}
    {limits : fictionet_proto_json.Limits} {doc : indexed.IndexedObject capacity}
    (parsed : indexed.object capacity source limits = ok (.Ok doc)) :
    ∃ found, member doc source query = ok found := by
  obtain ⟨root, cursor, found, _, rootRead, first, run, _, _⟩ :=
    snapshot_root_lookup_work (query := query) parsed
  have fits := (snapshot_lexemes parsed).1
  exact ⟨found, by simp [member, translated_node doc fits, rootRead, first, run]⟩

private theorem snapshot_string_eq_returns {capacity : Usize} {source expected : Slice U8}
    {limits : fictionet_proto_json.Limits} {doc : indexed.IndexedObject capacity} (index : Usize)
    (parsed : indexed.object capacity source limits = ok (.Ok doc)) :
    ∃ result, string_eq doc source index expected = ok result := by
  have fits := (snapshot_lexemes parsed).1
  have shape := snapshot_string_values parsed index
  cases found : nodeAt doc index with
  | none => exact ⟨false, by simp [string_eq, translated_node doc fits, found]⟩
  | some node =>
    cases kind : node.kind
    case String =>
      simp only [found, kind] at shape
      obtain ⟨text, _, quoted, inSource, spelling⟩ := shape
      obtain ⟨start, stop, interior, opening, closing, read, view⟩ :=
        read_quoted_interior source node.span quoted inSource
      have decoded : JoseAsciiAgreement.DecodedSpelling interior.val text := by simpa only [view] using spelling
      have compares : ∃ result, indexed.ascii_eq interior expected = ok result := by
        cases decoded with
        | ascii raw => exact ⟨_, (JoseAsciiAgreement.translated_ascii_spelling (expected := expected) raw).1⟩
        | nonAscii raw _ => exact ⟨false, (JoseAsciiAgreement.translated_non_ascii_spelling (expected := expected) raw).1⟩
      obtain ⟨result, compared⟩ := compares
      exact ⟨result, by simp [string_eq, translated_node doc fits, found, Node.impl.kind, kind, Node.impl.span,
        opening, closing, Slice.index_SliceIndexRangeUsizeSliceInst, read, compared]⟩
    all_goals exact ⟨false, by simp [string_eq, translated_node doc fits, found, Node.impl.kind, kind]⟩

theorem snapshot_member_eq_returns {capacity : Usize} {source fieldName expected : Slice U8}
    {limits : fictionet_proto_json.Limits} {doc : indexed.IndexedObject capacity}
    (parsed : indexed.object capacity source limits = ok (.Ok doc)) :
    ∃ result, json.member_eq (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity)
      doc source fieldName expected = ok result := by
  obtain ⟨selected, lookup⟩ := snapshot_member_returns (query := fieldName) parsed
  cases selected with
  | none => exact ⟨false, by simp [json.member_eq, lookup]⟩
  | some index =>
    obtain ⟨result, compare⟩ := snapshot_string_eq_returns (expected := expected) index parsed
    exact ⟨result, by simp [json.member_eq, lookup, compare]⟩

private theorem snapshot_header_returns {capacity : Usize} {source expected : Slice U8}
    {limits : fictionet_proto_json.Limits} {doc : indexed.IndexedObject capacity}
    (parsed : indexed.object capacity source limits = ok (.Ok doc)) :
    ∃ outcome, jwt.check_header (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity)
      doc source expected = ok outcome := by
  let alg := Array.to_slice (Array.make 3#usize [97#u8, 108#u8, 103#u8])
  let ed25519 := Array.to_slice (Array.make 7#usize [69#u8, 100#u8, 50#u8, 53#u8, 53#u8, 49#u8, 57#u8])
  let typ := Array.to_slice (Array.make 3#usize [116#u8, 121#u8, 112#u8])
  let crit := Array.to_slice (Array.make 4#usize [99#u8, 114#u8, 105#u8, 116#u8])
  let b64 := Array.to_slice (Array.make 3#usize [98#u8, 54#u8, 52#u8])
  obtain ⟨a, checkAlg⟩ := snapshot_member_eq_returns (fieldName := alg) (expected := ed25519) parsed
  obtain ⟨t, checkTyp⟩ := snapshot_member_eq_returns (fieldName := typ) (expected := expected) parsed
  obtain ⟨c, checkCrit⟩ := snapshot_member_returns (query := crit) parsed
  obtain ⟨b, checkB64⟩ := snapshot_member_returns (query := b64) parsed
  dsimp only [alg, ed25519, typ, crit, b64] at checkAlg checkTyp checkCrit checkB64
  simp only [jwt.check_header, lift, bind_ok, checkAlg, checkTyp, checkCrit, checkB64,
    core.slice.Slice.is_empty, Slice.length]
  cases a <;> cases t <;> cases c <;> cases b <;>
    by_cases empty : expected.val = [] <;> simp [empty]

private theorem snapshot_claims_return {capacity : Usize} {source : Slice U8}
    {limits : fictionet_proto_json.Limits} {doc : indexed.IndexedObject capacity}
    (parsed : indexed.object capacity source limits = ok (.Ok doc)) :
    ∃ outcome, jwt.parse_claims (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity)
      doc source = ok outcome := by
  obtain ⟨_, _, ⟨_, _, root, object, first, chain, parents, unique⟩, arrays⟩ := snapshot_chains parsed
  exact (snapshot_claims_result parsed root object first chain parents unique arrays).1

/-- Verification retains its caller-owned buffer sizes and configured JSON bounds. -/
structure VerificationWorkspaceBound (initial returned : jwt.Workspace) : Prop where
  header : returned.header.val.length = initial.header.val.length
  payload : returned.payload.val.length = initial.payload.val.length
  limits : returned.json_limits = initial.json_limits

private theorem compact_prefixes_fit {wire header payload outHeader outPayload : Slice U8}
    {decoded : compact.DecodedJws}
    (run : compact.decode_jws sharedBase64 wire header payload = ok (.Ok decoded, outHeader, outPayload))
    (sameHeader : outHeader.val.length = header.val.length)
    (samePayload : outPayload.val.length = payload.val.length) :
    decoded.header_bytes.val ≤ outHeader.val.length ∧
    decoded.payload_bytes.val ≤ outPayload.val.length ∧ decoded.signing_end.val ≤ wire.val.length := by
  obtain ⟨h, p, s, framed, hLen, hFits, pLen, pFits, _, sigLen, _, _⟩ :=
    translated_decode_sound sharedBase64 JoseProtoSpec.base64url shared_decodesOnly64
      wire header payload decoded outHeader outPayload run
  obtain ⟨same, _, _, sameRun, _, _, _, signing, _, _, _, _⟩ :=
    translated_decode_compact sharedBase64 JoseProtoSpec.base64url shared_decodes64
      JoseProtoSpec.base64url_no_dot h p s wire header payload framed sigLen hFits pFits
  have decodedEq := core.result.Result.Ok.inj (congrArg Prod.fst (ok_injective (sameRun.symm.trans run)))
  subst same
  refine ⟨by omega, by omega, ?_⟩
  by_contra tooLong
  rw [List.take_of_length_le (by omega : wire.val.length ≤ decoded.signing_end.val)] at signing
  have shorter : (JoseProtoSpec.signingInput JoseProtoSpec.base64url h p).length < wire.val.length := by
    rw [framed]
    simp [JoseProtoSpec.compact]
  have sameLength := congrArg List.length signing
  omega

/-- With a total Ed25519 verifier, every JWS call returns a Rust success or error, even for malformed compact or JSON
input. Both buffers retain their capacities on every path. On success the
returned size is an in-bounds payload prefix. -/
theorem translated_verify_jws_returns {V : Type} (impl : jwt.VerifyEd25519 V)
    (equation : JoseProtoSpec.Equation) (verifier : VerifierAgreement impl equation)
    (capacity : Usize) (wire expected : Slice U8) (key : Array U8 32#usize) (workspace : jwt.Workspace)
    :
    ∃ outcome returned restore, jwt.verify_jws capacity impl wire expected key workspace =
      ok (outcome, returned, restore) ∧ VerificationWorkspaceBound workspace returned ∧
      (∀ n, outcome = .Ok n → n.val ≤ returned.payload.val.length) := by
  obtain ⟨⟨outcome, outHeader, outPayload⟩, compactRun, sameHeader, samePayload, _⟩ :=
    ok_of_spec (shared_compact_decode_work wire workspace.header workspace.payload)
  let returned := {workspace with header := outHeader, payload := outPayload}
  let restore := fun ws : jwt.Workspace => {ws with json_limits := workspace.json_limits}
  have memory : VerificationWorkspaceBound workspace returned := ⟨sameHeader, samePayload, rfl⟩
  cases outcome with
  | Err error =>
    exact ⟨.Err error, returned, restore, by simp [jwt.verify_jws, compactRun, returned, restore,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual], memory, by simp⟩
  | Ok decoded =>
    obtain ⟨headerFits, payloadFits, signingFits⟩ := compact_prefixes_fit compactRun sameHeader samePayload
    obtain ⟨header, headerRead, _, _⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨decoded.header_bytes⟩ outHeader headerFits)
    obtain ⟨object, objectRun⟩ := JsonChains.snapshot_object_returns capacity header workspace.json_limits
    cases object with
    | Err error =>
      exact ⟨.Err error, returned, restore, by simp [jwt.verify_jws, compactRun, headerRead, objectRun, returned,
        restore, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual], memory, by simp⟩
    | Ok doc =>
      obtain ⟨checked, checkRun⟩ := snapshot_header_returns (expected := expected) objectRun
      cases checked with
      | Err error =>
        exact ⟨.Err error, returned, restore, by simp [jwt.verify_jws, compactRun, headerRead, objectRun, checkRun,
          returned, restore, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual], memory, by simp⟩
      | Ok _ =>
        obtain ⟨message, messageRead, _, _⟩ := ok_of_spec
          (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨decoded.signing_end⟩ wire signingFits)
        obtain ⟨verify, _, agrees⟩ := verifier
        have verdict := agrees key message decoded.signature
        have executes : ∃ result, impl.verify key message decoded.signature = ok result := ⟨_, verdict⟩
        obtain ⟨result, verifyRun⟩ := executes
        cases result with
        | Invalid =>
          exact ⟨.Err .Signature, returned, restore, by simp [jwt.verify_jws, compactRun, headerRead, objectRun,
            checkRun, messageRead, verifyRun, returned, restore, core.result.Result.Insts.CoreOpsTry.branch],
            memory, by simp⟩
        | Valid =>
          exact ⟨.Ok decoded.payload_bytes, returned, restore, by simp [jwt.verify_jws, compactRun, headerRead,
            objectRun, checkRun, messageRead, verifyRun, returned, restore,
            core.result.Result.Insts.CoreOpsTry.branch], memory,
            fun _ equal => (core.result.Result.Ok.inj equal) ▸ payloadFits⟩

/-- After JWS verification, JWT decoding returns a Rust result for every
payload, including nonobjects and wrong claim kinds. Success returns a
payload prefix within the original caller-provided capacity. -/
theorem translated_verify_jwt_returns {V : Type} (impl : jwt.VerifyEd25519 V)
    (equation : JoseProtoSpec.Equation) (verifier : VerifierAgreement impl equation)
    (capacity : Usize) (wire expected : Slice U8) (key : Array U8 32#usize) (workspace : jwt.Workspace)
    :
    ∃ outcome returned restore, jwt.verify_jwt capacity impl wire expected key workspace =
      ok (outcome, returned, restore) ∧ VerificationWorkspaceBound workspace returned ∧
      (∀ result, outcome = .Ok result → result.payload_bytes.val ≤ returned.payload.val.length) := by
  obtain ⟨jws, returned, restore, jwsRun, memory, prefixes⟩ :=
    translated_verify_jws_returns impl equation verifier capacity wire expected key workspace
  cases jws with
  | Err error =>
    exact ⟨.Err error, returned, (fun ws => {restore ws with json_limits := workspace.json_limits}),
      by simp [jwt.verify_jwt, jwsRun, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual], memory, by simp⟩
  | Ok n =>
    have fits := prefixes n rfl
    obtain ⟨payload, payloadRead, _, _⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨n⟩ returned.payload fits)
    let restorePayload := fun ws : jwt.Workspace =>
      {restore {ws with json_limits := returned.json_limits} with json_limits := workspace.json_limits}
    obtain ⟨object, objectRun⟩ := JsonChains.snapshot_object_returns capacity payload returned.json_limits
    cases object with
    | Err error =>
      exact ⟨.Err error, returned, restorePayload, by simp [jwt.verify_jwt, restorePayload, jwsRun, payloadRead, objectRun,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual], memory, by simp⟩
    | Ok doc =>
      obtain ⟨checked, claimsRun⟩ := snapshot_claims_return objectRun
      cases checked with
      | Err error =>
        exact ⟨.Err error, returned, restorePayload, by simp [jwt.verify_jwt, restorePayload, jwsRun, payloadRead, objectRun, claimsRun,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual], memory, by simp⟩
      | Ok claims =>
        exact ⟨.Ok ⟨n, claims⟩, returned, restorePayload, by simp [jwt.verify_jwt, restorePayload, jwsRun, payloadRead, objectRun, claimsRun,
          core.result.Result.Insts.CoreOpsTry.branch], memory,
          fun _ equal => (core.result.Result.Ok.inj equal) ▸ fits⟩

end JoseCodec
