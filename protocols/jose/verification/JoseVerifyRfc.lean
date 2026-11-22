module

public import JoseDecodeSound
public import JoseVerifyCodec
public import JoseJwkRfc
public import JoseRfc
public import JoseSatisfiable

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
  §5.2 compact validation (`CompactValidation`) with the RFC 4648 decoder
  that refuses nonzero pad bits, the RFC 8259 header object, duplicate
  refusal, the fully specified `Ed25519` algorithm verified by RFC 8032, no
  supported extension and every `crit` choice; and the payload it returns
  is the validated payload.
-/

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose

namespace JoseVerifyRfc

open JoseCodec JoseProtoSpec JoseJwkRfc JoseProtoSpec.Satisfiable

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
    JoseProtoSpec.CompactValidation (JoseProtoSpec.decode64 .reject) JoseProtoSpec.JoseObject
      .reject (· = JoseProtoSpec.utf8 "Ed25519") (fun _ => False) critical
      (fun members signing signature =>
        JoseProtoSpec.lookup (JoseProtoSpec.utf8 "alg") members =
            some (.text (JoseProtoSpec.utf8 "Ed25519")) ∧
          CryptoSpec.ed25519Verify equation.usesCofactor key.val signing signature = true)
      wire.val (final.payload.val.take n.val) := by
  have sound : DecodesOnly64 impl base64url := ⟨progress, decodesOnly⟩
  unfold jwt.verify_compact at accepted
  obtain ⟨⟨r, header', payload'⟩, decodeRun, accepted⟩ := bind_inv accepted
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
  | Ok decoded =>
  obtain ⟨h, p, s, onWire, hLen, hFits, pLen, pFits, sigVal, sLen, hVal, pVal⟩ :=
    translated_decode_sound impl base64url sound wire workspace.header workspace.payload decoded
      header' payload' decodeRun
  obtain ⟨decoded', header'', payload'', run', _, _, _, signing, _⟩ :=
    translated_decode_compact impl base64url decodes base64url_no_dot h p s wire workspace.header
      workspace.payload onWire sLen hFits pFits
  rw [decodeRun] at run'
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run'
  obtain ⟨rfl, rfl, rfl⟩ := run'
  obtain ⟨flow, flowRun, accepted⟩ := bind_inv accepted
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at flowRun
  subst flowRun
  obtain ⟨headerBytes, headerRun, accepted⟩ := bind_inv accepted
  obtain ⟨headerView, headerIndex, headerVal, _⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨decoded.header_bytes⟩ header'
      (by
        change decoded.header_bytes.val ≤ header'.val.length
        rw [hVal, List.length_append, List.length_drop]
        omega))
  rw [Slice.index_SliceIndexRangeToUsizeSliceInst, headerIndex] at headerRun
  simp only [ok.injEq] at headerRun
  subst headerRun
  have headerMeaning : headerView.val = h := by
    rw [headerVal, List.slice, Nat.sub_zero, List.drop_zero, hVal, hLen, List.take_left]
  obtain ⟨r1, parseRun, accepted⟩ := bind_inv accepted
  cases r1 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
  | Ok doc =>
  obtain ⟨members, value, object, unique, member, string⟩ :=
    parses headerView workspace.json_limits doc parseRun
  rw [headerMeaning] at object
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at accepted
  obtain ⟨r2, checkRun, accepted⟩ := bind_inv accepted
  cases r2 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
  | Ok done =>
  cases done
  have grammar := (translated_check_header _ doc headerView expected members value
    ⟨unique, member, string⟩).mp checkRun
  simp only [bind_ok] at accepted
  obtain ⟨signingBytes, signingRun, accepted⟩ := bind_inv accepted
  have signingFits : decoded.signing_end.val ≤ wire.val.length := by
    have smaller : (signingInput base64url h p).length < wire.val.length := by
      rw [onWire]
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
  have signingMeaning : signingView.val = signingInput base64url h p := by
    change signingView.val = wire.val.slice 0 decoded.signing_end.val at signingVal
    simpa [signingVal, List.slice] using signing
  obtain ⟨verdict, verifyRun, accepted⟩ := bind_inv accepted
  rw [verifies, signingMeaning, sigVal] at verifyRun
  simp only [ok.injEq] at verifyRun
  subst verifyRun
  by_cases valid : CryptoSpec.ed25519Verify equation.usesCofactor key.val
      (signingInput base64url h p) s = true
  · simp only [valid, ↓reduceIte, ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at accepted
    obtain ⟨rfl, rfl, _⟩ := accepted
    obtain ⟨u, ne, alg, typ, crit, b64, cty⟩ := grammar
    have payloadMeaning : payload'.val.take decoded.payload_bytes.val = p := by
      rw [pVal, pLen, List.take_left]
    simp only [payloadMeaning]
    refine ⟨base64url h, base64url p, base64url s, h, s, members, members, base64url_no_dot h,
      base64url_no_dot p, base64url_no_dot s, ?_, decode64_base64url h, object,
      profile_resolves_unique unique, header_refines ⟨u, ne, alg, typ, crit, b64, cty⟩, ?_,
      decode64_base64url p, decode64_base64url s, alg, ?_⟩
    · rw [onWire]
      simp [compact, signingInput]
    · cases critical <;> simp [CriticalChoice.Holds, CriticalProducer, crit]
    · simpa [signingInput] using valid
  · simp [valid] at accepted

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
    ∃ h p s members, wire.val = compact base64url h p s ∧ s.length = 64 ∧
      JoseObject h members ∧ NamesUnique members ∧ HeaderGrammar expected.val members ∧
      CryptoSpec.ed25519Verify equation.usesCofactor key.val (signingInput base64url h p) s = true ∧
      final.payload.val.take n.val = p ∧ n.val = p.length ∧
      final.json_limits = workspace.json_limits ∧ final.text = workspace.text := by
  have sound : DecodesOnly64 impl base64url := ⟨progress, decodesOnly⟩
  unfold jwt.verify_compact at accepted
  obtain ⟨⟨r, header', payload'⟩, decodeRun, accepted⟩ := bind_inv accepted
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
  | Ok decoded =>
  obtain ⟨h, p, s, onWire, hLen, hFits, pLen, pFits, sigVal, sLen, hVal, pVal⟩ :=
    translated_decode_sound impl base64url sound wire workspace.header workspace.payload decoded
      header' payload' decodeRun
  obtain ⟨decoded', header'', payload'', run', _, _, _, signing, _⟩ :=
    translated_decode_compact impl base64url decodes base64url_no_dot h p s wire workspace.header
      workspace.payload onWire sLen hFits pFits
  rw [decodeRun] at run'
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run'
  obtain ⟨rfl, rfl, rfl⟩ := run'
  obtain ⟨flow, flowRun, accepted⟩ := bind_inv accepted
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at flowRun
  subst flowRun
  obtain ⟨headerBytes, headerRun, accepted⟩ := bind_inv accepted
  obtain ⟨headerView, headerIndex, headerVal, _⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨decoded.header_bytes⟩ header'
      (by
        change decoded.header_bytes.val ≤ header'.val.length
        rw [hVal, List.length_append, List.length_drop]
        omega))
  rw [Slice.index_SliceIndexRangeToUsizeSliceInst, headerIndex] at headerRun
  simp only [ok.injEq] at headerRun
  subst headerRun
  have headerMeaning : headerView.val = h := by
    rw [headerVal, List.slice, Nat.sub_zero, List.drop_zero, hVal, hLen, List.take_left]
  obtain ⟨r1, parseRun, accepted⟩ := bind_inv accepted
  cases r1 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
  | Ok doc =>
  obtain ⟨members, value, object, unique, member, string⟩ :=
    parses headerView workspace.json_limits doc parseRun
  rw [headerMeaning] at object
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at accepted
  obtain ⟨r2, checkRun, accepted⟩ := bind_inv accepted
  cases r2 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
  | Ok done =>
  cases done
  have grammar := (translated_check_header _ doc headerView expected members value
    ⟨unique, member, string⟩).mp checkRun
  simp only [bind_ok] at accepted
  obtain ⟨signingBytes, signingRun, accepted⟩ := bind_inv accepted
  have signingFits : decoded.signing_end.val ≤ wire.val.length := by
    have smaller : (signingInput base64url h p).length < wire.val.length := by
      rw [onWire]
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
  have signingMeaning : signingView.val = signingInput base64url h p := by
    change signingView.val = wire.val.slice 0 decoded.signing_end.val at signingVal
    simpa [signingVal, List.slice] using signing
  obtain ⟨verdict, verifyRun, accepted⟩ := bind_inv accepted
  rw [verifies, signingMeaning, sigVal] at verifyRun
  simp only [ok.injEq] at verifyRun
  subst verifyRun
  by_cases valid : CryptoSpec.ed25519Verify equation.usesCofactor key.val
      (signingInput base64url h p) s = true
  · simp only [valid, ↓reduceIte, ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at accepted
    obtain ⟨rfl, rfl, _⟩ := accepted
    have payloadMeaning : payload'.val.take decoded.payload_bytes.val = p := by
      rw [pVal, pLen, List.take_left]
    exact ⟨h, p, s, members, onWire, sLen, object, unique, grammar, valid, payloadMeaning, pLen,
      rfl, rfl⟩
  · simp [valid] at accepted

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
      ok (.Ok n, final, back) := by
  obtain ⟨decoded, outHeader, outPayload, decodedRun, headerLen, _, rawSig, receivedSigning,
    headerVal, _, _, _⟩ :=
    translated_decode_compact impl base64url decodes base64url_no_dot header payload signature wire
      workspace.header workspace.payload onWire signatureSize headerFits payloadFits
  let headerRange : core.ops.range.RangeTo Usize := ⟨decoded.header_bytes⟩
  let signingRange : core.ops.range.RangeTo Usize := ⟨decoded.signing_end⟩
  obtain ⟨parsedHeader, getHeader, parsedHeaderVal, _⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec headerRange outHeader (by
      change decoded.header_bytes.val ≤ outHeader.val.length
      rw [headerVal, List.length_append, List.length_drop]
      omega))
  have signingFits : decoded.signing_end.val ≤ wire.val.length := by
    have smaller : (signingInput base64url header payload).length < wire.val.length := by
      rw [onWire]
      simp [compact]
    by_contra outside
    have long : wire.val.length ≤ decoded.signing_end.val := by omega
    rw [List.take_of_length_le long] at receivedSigning
    have len := congrArg List.length receivedSigning
    omega
  obtain ⟨signingBytes, getSigning, signingView, _⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec signingRange wire signingFits)
  have headerMeaning : parsedHeader.val = header := by
    change parsedHeader.val = outHeader.val.slice 0 decoded.header_bytes.val at parsedHeaderVal
    rw [parsedHeaderVal, List.slice, Nat.sub_zero, List.drop_zero, headerVal, headerLen,
      List.take_left]
  obtain ⟨parsed, getsObject, checks⟩ := headerAccepted parsedHeader headerMeaning
  have signingMeaning : signingBytes.val = signingInput base64url header payload := by
    change signingBytes.val = wire.val.slice 0 decoded.signing_end.val at signingView
    simpa [signingView, List.slice] using receivedSigning
  have verified := verifies key signingBytes decoded.signature
  rw [rawSig, signingMeaning, valid] at verified
  dsimp only [headerRange] at getHeader
  dsimp only [signingRange] at getSigning
  refine ⟨decoded.payload_bytes, {workspace with header := outHeader, payload := outPayload},
    fun ws => {ws with json_limits := workspace.json_limits}, ?_⟩
  simp [jwt.verify_compact, decodedRun, getHeader, getsObject, checks, getSigning, verified,
    core.result.Result.Insts.CoreOpsTry.branch]

end JoseVerifyRfc
