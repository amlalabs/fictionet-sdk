module

public import FictionetProtoJose.Groups.jwt_Workspace
public import JoseProofs.Effect.CompactDecode
public import JoseProofs.Effect.HeaderCodec
public import JoseProofs.Effect.Jwk
public import Jose.Spec.Rfc
public import Jose.Facts.Base64
public import Jose.Witnesses.Fixtures
import all FictionetProtoJose.Groups.jwt_Workspace

/-!
# Effect lemmas for `jwt.verify_compact`
-/

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose JoseProtoSpec JoseCodec JoseJwkRfc

namespace JoseVerifyEffect

/-- Named unpacking of a header parser's postcondition. -/
structure HeaderParsed {O : Type} (jsonImpl : json.JsonObject O) (bytes : Slice U8) (doc : O) where
  members : JoseProtoSpec.Object
  value : Usize → JoseProtoSpec.Value
  object : JoseProtoSpec.JoseObject bytes.val members
  unique : JoseProtoSpec.NamesUnique members
  member : ∀ fieldName : Slice U8, ∃ found : Option Usize,
    jsonImpl.member doc bytes fieldName = ok found ∧
      found.map value = JoseProtoSpec.lookup fieldName.val members
  string : ∀ (i : Usize) (query : Slice U8),
    jsonImpl.string_eq doc bytes i query = ok (decide (value i = .text query.val))

theorem headerParsed_of {O : Type} {jsonImpl : json.JsonObject O} {bytes : Slice U8} {doc : O}
    (h : ∃ (members : JoseProtoSpec.Object) (value : Usize → JoseProtoSpec.Value),
      JoseProtoSpec.JoseObject bytes.val members ∧ JoseProtoSpec.NamesUnique members ∧
      (∀ fieldName : Slice U8, ∃ found : Option Usize,
        jsonImpl.member doc bytes fieldName = ok found ∧
          found.map value = JoseProtoSpec.lookup fieldName.val members) ∧
      (∀ (i : Usize) (query : Slice U8), jsonImpl.string_eq doc bytes i query =
        ok (decide (value i = .text query.val)))) :
    Nonempty (HeaderParsed jsonImpl bytes doc) := by
  casesm* ∃ _, _
  casesm* _ ∧ _
  exact ⟨{
    members := _, value := _, object := by assumption, unique := by assumption,
    member := by assumption, string := by assumption }⟩

/-- What an accepted `jwt.verify_compact` read from the wire and checked. -/
structure VerifyCompactFacts (equation : Equation) (wire expected : Slice U8)
    (key : Array U8 32#usize) (workspace : jwt.Workspace) (n : Usize) (final : jwt.Workspace) where
  h : Bytes
  p : Bytes
  s : Bytes
  members : Object
  onWire : wire.val = compact base64url h p s
  sigLen : s.length = 64
  object : JoseObject h members
  unique : NamesUnique members
  grammar : HeaderGrammar expected.val members
  valid : CryptoSpec.ed25519Verify equation.usesCofactor key.val (signingInput base64url h p) s = true
  payloadMeaning : final.payload.val.take n.val = p
  payloadLen : n.val = p.length
  limits : final.json_limits = workspace.json_limits
  text : final.text = workspace.text

theorem verify_compact_facts_effect {B P O V : Type} (impl : compact.Base64Url B)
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
    Nonempty (VerifyCompactFacts equation wire expected key workspace n final) := by
  have sound : DecodesOnly64 impl base64url := ⟨progress, decodesOnly⟩
  unfold jwt.verify_compact at accepted
  obtain ⟨⟨r, header', payload'⟩, decodeRun, accepted⟩ := bind_inv accepted
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
  | Ok decoded =>
  obtain ⟨ds⟩ :=
    translated_decode_sound impl base64url sound wire workspace.header workspace.payload decoded
      header' payload' decodeRun
  obtain ⟨dc⟩ :=
    translated_decode_compact impl base64url decodes base64url_no_dot ds.h ds.p ds.s wire
      workspace.header workspace.payload ds.spelling ds.sigLen ds.headerFits ds.payloadFits
  have run' := dc.run
  rw [decodeRun] at run'
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run'
  obtain ⟨hdec, hhdr, hpay⟩ := run'
  have signing : wire.val.take decoded.signing_end.val = signingInput base64url ds.h ds.p :=
    (congrArg (fun d => wire.val.take d.signing_end.val) hdec).trans dc.signing
  obtain ⟨flow, flowRun, accepted⟩ := bind_inv accepted
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at flowRun
  subst flowRun
  obtain ⟨headerBytes, headerRun, accepted⟩ := bind_inv accepted
  obtain ⟨headerView, headerIndex, headerVal, _⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨decoded.header_bytes⟩ header'
      (by
        change decoded.header_bytes.val ≤ header'.val.length
        rw [ds.headerOut, List.length_append, List.length_drop]
        have := ds.headerLen; have := ds.headerFits; omega))
  rw [Slice.index_SliceIndexRangeToUsizeSliceInst, headerIndex] at headerRun
  simp only [ok.injEq] at headerRun
  subst headerRun
  have headerMeaning : headerView.val = ds.h := by
    rw [headerVal, List.slice, Nat.sub_zero, List.drop_zero, ds.headerOut, ds.headerLen,
      List.take_left]
  obtain ⟨r1, parseRun, accepted⟩ := bind_inv accepted
  cases r1 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
  | Ok doc =>
  obtain ⟨hp⟩ := headerParsed_of (parses headerView workspace.json_limits doc parseRun)
  have object := hp.object
  rw [headerMeaning] at object
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at accepted
  obtain ⟨r2, checkRun, accepted⟩ := bind_inv accepted
  cases r2 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
  | Ok done =>
  cases done
  have grammar := (translated_check_header _ doc headerView expected hp.members hp.value
    ⟨hp.unique, hp.member, hp.string⟩).mp checkRun
  simp only [bind_ok] at accepted
  obtain ⟨signingBytes, signingRun, accepted⟩ := bind_inv accepted
  have signingFits : decoded.signing_end.val ≤ wire.val.length := by
    have smaller : (signingInput base64url ds.h ds.p).length < wire.val.length := by
      rw [ds.spelling]
      simp [compact]
    by_contra outside
    have long : wire.val.length ≤ decoded.signing_end.val := by omega
    rw [List.take_of_length_le long] at signing
    have len := congrArg List.length signing
    omega
  obtain ⟨signingView, signingIndex, signingVal, _⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨decoded.signing_end⟩ wire
      signingFits)
  rw [Slice.index_SliceIndexRangeToUsizeSliceInst, signingIndex] at signingRun
  simp only [ok.injEq] at signingRun
  subst signingRun
  have signingMeaning : signingView.val = signingInput base64url ds.h ds.p := by
    change signingView.val = wire.val.slice 0 decoded.signing_end.val at signingVal
    simpa [signingVal, List.slice] using signing
  obtain ⟨verdict, verifyRun, accepted⟩ := bind_inv accepted
  rw [verifies, signingMeaning, ds.sigVal] at verifyRun
  simp only [ok.injEq] at verifyRun
  subst verifyRun
  by_cases valid : CryptoSpec.ed25519Verify equation.usesCofactor key.val
      (signingInput base64url ds.h ds.p) ds.s = true
  · simp only [valid, ↓reduceIte, ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at accepted
    obtain ⟨rfl, rfl, _⟩ := accepted
    have payloadMeaning : payload'.val.take decoded.payload_bytes.val = ds.p := by
      rw [ds.payloadOut, ds.payloadLen, List.take_left]
    exact ⟨{
      h := ds.h, p := ds.p, s := ds.s, members := hp.members, onWire := ds.spelling,
      sigLen := ds.sigLen, object := object, unique := hp.unique, grammar := grammar, valid := valid,
      payloadMeaning := payloadMeaning, payloadLen := ds.payloadLen, limits := rfl, text := rfl }⟩
  · simp [valid] at accepted

/-- A canonically encoded JWS whose header the parser accepts and checks
reaches its verifier with the exact received signing bytes. -/
theorem verify_compact_of_checked_header {B P O V : Type} (impl : compact.Base64Url B)
    (parser : json.ParseObject P O) (verifier : jwt.VerifyEd25519 V)
    (equation : Equation) (verify : Bytes → Bytes → Bytes → Bool)
    (coreAgreement : VerifyContract equation verify)
    (invoke : ∀ (key : Array U8 32#usize) (message : Slice U8) (signature : Array U8 64#usize),
      verifier.verify key message signature =
        ok (if verify key.val message.val signature.val then .Valid else .Invalid))
    (encode64 : Bytes → Bytes) (decodes : Decodes64 impl encode64)
    (noDot : ∀ raw, dot ∉ encode64 raw)
    (header payload signature : Bytes) (wire expected : Slice U8)
    (key : Array U8 32#usize) (workspace : jwt.Workspace)
    (onWire : wire.val = compact encode64 header payload signature)
    (signatureSize : signature.length = 64)
    (headerFits : header.length ≤ workspace.header.val.length)
    (payloadFits : payload.length ≤ workspace.payload.val.length)
    (headerAccepted : ∀ bytes : Slice U8, bytes.val = header →
      ∃ doc, parser.object bytes workspace.json_limits = ok (.Ok doc) ∧
        jwt.check_header parser.JsonObjectInst doc bytes expected = ok (.Ok ())) :
    ∃ outcome final restore,
      jwt.verify_compact impl parser verifier wire expected key workspace =
        ok (outcome, final, restore) ∧
      ((∃ n, outcome = .Ok n) ↔ CryptoSpec.ed25519Verify
        equation.usesCofactor key.val (signingInput encode64 header payload) signature = true) := by
  obtain ⟨dec⟩ :=
    translated_decode_compact impl encode64 decodes noDot header payload signature wire
      workspace.header workspace.payload onWire signatureSize headerFits payloadFits
  have decodedRun := dec.run
  have headerLen := dec.headerLen
  have rawSig := dec.sigVal
  have receivedSigning := dec.signing
  have headerVal := dec.headerOut
  have headerMemory := dec.headerMem
  let headerRange : core.ops.range.RangeTo Usize := ⟨dec.decoded.header_bytes⟩
  let signingRange : core.ops.range.RangeTo Usize := ⟨dec.decoded.signing_end⟩
  obtain ⟨parsedHeader, getHeader, parsedHeaderVal, _⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec headerRange dec.header' (by
      change dec.decoded.header_bytes.val ≤ dec.header'.val.length
      omega))
  have signingFits : dec.decoded.signing_end.val ≤ wire.val.length := by
    have smaller : (signingInput encode64 header payload).length < wire.val.length := by
      rw [onWire]
      simp [compact]
    by_contra outside
    have n : wire.val.length ≤ dec.decoded.signing_end.val := by omega
    rw [List.take_of_length_le n] at receivedSigning
    have len := congrArg List.length receivedSigning
    omega
  obtain ⟨signingBytes, getSigning, signingView, _⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec signingRange wire signingFits)
  have headerMeaning : parsedHeader.val = header := by
    change parsedHeader.val = dec.header'.val.slice 0 dec.decoded.header_bytes.val at parsedHeaderVal
    rw [parsedHeaderVal, List.slice, Nat.sub_zero, List.drop_zero, headerVal, headerLen,
      List.take_left]
  obtain ⟨parsed, getsObject, checks⟩ := headerAccepted parsedHeader headerMeaning
  have signingMeaning : signingBytes.val = signingInput encode64 header payload := by
    change signingBytes.val = wire.val.slice 0 dec.decoded.signing_end.val at signingView
    simpa [signingView, List.slice] using receivedSigning
  have verified := invoke key signingBytes dec.decoded.signature
  rw [rawSig, signingMeaning, coreAgreement _ _ _] at verified
  dsimp only [headerRange] at getHeader
  dsimp only [signingRange] at getSigning
  by_cases verdict : CryptoSpec.ed25519Verify equation.usesCofactor
      key.val (signingInput encode64 header payload) signature = true
  · exists .Ok dec.decoded.payload_bytes, {workspace with header := dec.header', payload := dec.payload'},
      fun ws => {ws with json_limits := workspace.json_limits}
    refine ⟨?_, by simp [verdict]⟩
    simp [jwt.verify_compact, decodedRun, getHeader, getsObject, checks, getSigning, verified,
      verdict, core.result.Result.Insts.CoreOpsTry.branch]
  · exists .Err .Signature, {workspace with header := dec.header', payload := dec.payload'},
      fun ws => {ws with json_limits := workspace.json_limits}
    refine ⟨?_, by simp [verdict]⟩
    simp [jwt.verify_compact, decodedRun, getHeader, getsObject, checks, getSigning, verified,
      verdict, core.result.Result.Insts.CoreOpsTry.branch]

/-- A canonically encoded JWS whose header the parser accepts and checks,
signed with a signature the verifier accepts, is accepted. -/
theorem verify_compact_accepts_effect {B P O V : Type} (impl : compact.Base64Url B)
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
      ok (.Ok n, final, back) := by
  obtain ⟨outcome, final, back, hres⟩ :=
    verify_compact_of_checked_header impl parser verifier equation
      (CryptoSpec.ed25519Verify equation.usesCofactor) (fun _ _ _ => rfl) verifies
      base64url decodes base64url_no_dot header payload signature wire expected key workspace
      onWire signatureSize headerFits payloadFits headerAccepted
  obtain ⟨n, rfl⟩ := hres.2.mpr valid
  exact ⟨n, final, back, hres.1⟩

/-- Every JWS `jwt.verify_compact` accepts meets RFC 7515 §5.2 compact validation. -/
theorem verify_compact_of_facts {equation : JoseProtoSpec.Equation} {wire expected : Slice U8}
    {key : Array U8 32#usize} {workspace : jwt.Workspace} {n : Usize} {final : jwt.Workspace}
    (vf : VerifyCompactFacts equation wire expected key workspace n final)
    (critical : JoseProtoSpec.CriticalChoice) :
    JoseProtoSpec.RfcEd25519CompactValidation .reject .reject (fun _ => False) critical equation
      key.val wire.val (final.payload.val.take n.val) := by
  unfold JoseProtoSpec.RfcEd25519CompactValidation JoseProtoSpec.ed25519FullyValidate
  rw [vf.payloadMeaning]
  exists base64url vf.h, base64url vf.p, base64url vf.s, vf.h, vf.s, vf.members, vf.members
  refine ⟨base64url_no_dot vf.h, base64url_no_dot vf.p, base64url_no_dot vf.s, ?_⟩
  refine ⟨?_, JoseProtoSpec.Satisfiable.decode64_base64url vf.h, vf.object, ?_⟩
  · rw [vf.onWire]
    simp [compact, signingInput]
  · refine ⟨profile_resolves_unique vf.unique, header_refines vf.grammar, ?_, ?_⟩
    · have crit := vf.grammar.crit
      cases critical <;> simp [CriticalChoice.Holds, CriticalProducer, crit]
    · refine ⟨JoseProtoSpec.Satisfiable.decode64_base64url vf.p,
        JoseProtoSpec.Satisfiable.decode64_base64url vf.s, vf.grammar.alg, ?_⟩
      simpa [signingInput] using vf.valid

end JoseVerifyEffect
