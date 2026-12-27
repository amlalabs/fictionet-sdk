module

public import JoseProofs.Effect.VerifyCompact
public import JoseProofs.Effect.Claims
import all FictionetProtoJose.Groups.jwt_verify_compact_jwt

/-!
# Effect lemmas for `jwt.verify_compact_jwt`
-/

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose JoseProtoSpec JoseCodec JoseJwkRfc
  JoseProtoSpec.Satisfiable JoseVerifyEffect

namespace JoseJwtRfc

/-- A prefix the translated range index returns. -/
theorem index_to_ok {s x : Slice U8} {e : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) s ⟨e⟩ = ok x) :
    e.val ≤ s.val.length ∧ x.val = s.val.take e.val := by
  rw [Slice.index_SliceIndexRangeToUsizeSliceInst] at h
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at h
  split at h
  · rename_i fits
    simp only [ok.injEq] at h
    subst h
    exact ⟨fits, by simp [List.slice]⟩
  · simp at h

/-- Named unpacking of a JWT JSON object parser's postcondition. -/
structure JwtParsed {O : Type} (jsonImpl : json.JsonObject O) (bytes : Slice U8) (doc : O) where
  members : JoseProtoSpec.Object
  value : Usize → JoseProtoSpec.Value
  handle : Bytes → Option Usize
  range : Usize → json.Span
  object : JoseProtoSpec.JoseObject bytes.val members
  unique : JoseProtoSpec.NamesUnique members
  member : ∀ fieldName : Slice U8,
    jsonImpl.member doc bytes fieldName = ok (handle fieldName.val)
  found : ∀ fieldName : Bytes, (handle fieldName).map value = JoseProtoSpec.lookup fieldName members
  kind : ∀ i, ∃ k : json.Kind, jsonImpl.kind doc i = ok k ∧
    match value i with
    | .text _ => k = .String
    | .number _ => k = .Number
    | .texts _ => k = .Array
    | .bool _ => k ≠ .String ∧ k ≠ .Number
    | .other => k ≠ .String ∧ k ≠ .Number
  strings : ∀ i, jsonImpl.kind doc i = ok .Array →
    jsonImpl.strings doc i = ok (match value i with | .texts _ => true | _ => false)
  span : ∀ i, jsonImpl.span doc i = ok (range i)
  string : ∀ (i : Usize) (query : Slice U8),
    jsonImpl.string_eq doc bytes i query = ok (decide (value i = .text query.val))
  hasString : ∀ (i : Usize) (query : Slice U8) (ss : List Bytes), value i = .texts ss →
    jsonImpl.has_string doc bytes i query = ok true → query.val ∈ ss
  copies : ∀ (i : Usize) (output final : Slice U8) (n : Usize),
    jsonImpl.copy_text doc bytes i output = ok (.Ok n, final) →
    final.length = output.length ∧ n.val ≤ output.length ∧
      value i = .text (final.val.take n.val)
  elements : ∀ i ss, value i = .texts ss → ∀ k : Usize, ∃ r,
    jsonImpl.element doc i k = ok r ∧ r.map value = (ss[k.val]?).map .text
  orders : ∀ (i : Usize) (q : Rat) (now : U64), value i = .number q →
    jsonImpl.number_order doc bytes i now =
      ok (.Ok (if q < now.val then .Less else if q = now.val then .Equal else .Greater))

theorem jwtParsed_of {O : Type} {jsonImpl : json.JsonObject O} {bytes : Slice U8} {doc : O}
    (h : ∃ (members : JoseProtoSpec.Object) (value : Usize → JoseProtoSpec.Value)
      (handle : Bytes → Option Usize) (range : Usize → json.Span),
      JoseProtoSpec.JoseObject bytes.val members ∧ JoseProtoSpec.NamesUnique members ∧
      (∀ fieldName : Slice U8,
        jsonImpl.member doc bytes fieldName = ok (handle fieldName.val)) ∧
      (∀ fieldName : Bytes, (handle fieldName).map value = JoseProtoSpec.lookup fieldName members) ∧
      (∀ i, ∃ k : json.Kind, jsonImpl.kind doc i = ok k ∧
        match value i with
        | .text _ => k = .String
        | .number _ => k = .Number
        | .texts _ => k = .Array
        | .bool _ => k ≠ .String ∧ k ≠ .Number
        | .other => k ≠ .String ∧ k ≠ .Number) ∧
      (∀ i, jsonImpl.kind doc i = ok .Array →
        jsonImpl.strings doc i =
          ok (match value i with | .texts _ => true | _ => false)) ∧
      (∀ i, jsonImpl.span doc i = ok (range i)) ∧
      (∀ (i : Usize) (query : Slice U8), jsonImpl.string_eq doc bytes i query =
        ok (decide (value i = .text query.val))) ∧
      (∀ (i : Usize) (query : Slice U8) (ss : List Bytes), value i = .texts ss →
        jsonImpl.has_string doc bytes i query = ok true → query.val ∈ ss) ∧
      (∀ (i : Usize) (output final : Slice U8) (n : Usize),
        jsonImpl.copy_text doc bytes i output = ok (.Ok n, final) →
        final.length = output.length ∧ n.val ≤ output.length ∧
          value i = .text (final.val.take n.val)) ∧
      (∀ i ss, value i = .texts ss → ∀ k : Usize, ∃ r,
        jsonImpl.element doc i k = ok r ∧ r.map value = (ss[k.val]?).map .text) ∧
      (∀ (i : Usize) (q : Rat) (now : U64), value i = .number q →
        jsonImpl.number_order doc bytes i now =
          ok (.Ok (if q < now.val then .Less else if q = now.val then .Equal else .Greater)))) :
    Nonempty (JwtParsed jsonImpl bytes doc) := by
  casesm* ∃ _, _
  casesm* _ ∧ _
  exact ⟨{
    members := _, value := _, handle := _, range := _,
    object := by assumption, unique := by assumption, member := by assumption,
    found := by assumption, kind := by assumption, strings := by assumption,
    span := by assumption, string := by assumption, hasString := by assumption,
    copies := by assumption, elements := by assumption, orders := by assumption }⟩

theorem verify_compact_jwt_effect {B P O V : Type} (impl : compact.Base64Url B)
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
        jwt.parse_claims parser.JsonObjectInst doc payload = ok (.Ok verified.claims) := by
  have headerParses : ∀ (bytes : Slice U8) (limits : fictionet_proto_json.Limits) (doc : O),
      parser.object bytes limits = ok (.Ok doc) →
      ∃ (members : JoseProtoSpec.Object) (value : Usize → JoseProtoSpec.Value),
        JoseProtoSpec.JoseObject bytes.val members ∧ JoseProtoSpec.NamesUnique members ∧
        (∀ fieldName : Slice U8, ∃ found : Option Usize,
          parser.JsonObjectInst.member doc bytes fieldName = ok found ∧
            found.map value = JoseProtoSpec.lookup fieldName.val members) ∧
        (∀ (i : Usize) (query : Slice U8), parser.JsonObjectInst.string_eq doc bytes i query =
          ok (decide (value i = .text query.val))) := by
    intro bytes limits doc h
    obtain ⟨jp⟩ := jwtParsed_of (parses bytes limits doc h)
    exists jp.members, jp.value
    exact ⟨jp.object, jp.unique, fun f => ⟨_, jp.member f, jp.found _⟩, jp.string⟩
  unfold jwt.verify_compact_jwt at accepted
  obtain ⟨⟨r, ws1, back1⟩, compactRun, h⟩ := bind_inv accepted
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok n =>
  obtain ⟨vf⟩ := verify_compact_facts_effect impl parser verifier equation decodes progress
    decodesOnly headerParses verifies wire expected key workspace n ws1 back1 compactRun
  have compactValid := verify_compact_of_facts vf critical
  replace h := JoseClaimsRfc.continue_inv h
  simp only at h
  obtain ⟨payload, payloadRun, h⟩ := bind_inv h
  obtain ⟨_, payloadVal⟩ := index_to_ok payloadRun
  have payloadTaken := payloadVal
  rw [vf.payloadMeaning] at payloadVal
  obtain ⟨doc, docRun, h⟩ := bind_inv h
  cases doc with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok doc =>
  obtain ⟨jp⟩ := jwtParsed_of (parses payload ws1.json_limits doc docRun)
  let claimMembers := jp.members
  have claimsObject := jp.object
  have claimsObjectPayload := claimsObject
  rw [payloadVal] at claimsObject
  replace h := JoseClaimsRfc.continue_inv h
  simp only at h
  obtain ⟨⟨r2, text2⟩, claimsRun, h⟩ := bind_inv h
  cases r2 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok checked =>
  obtain ⟨claims, claimsGrammar, claimsValid0⟩ := JoseClaimsRfc.validate_claims_effect
    parser.JsonObjectInst doc payload claimMembers jp.value jp.handle jp.range jp.unique jp.member
    jp.found jp.kind jp.strings jp.span jp.string jp.hasString jp.copies jp.elements jp.orders
    recipient ws1.text checked text2 claimsRun
  have claimsValid := claims_valid_zero_leeway claimsValid0
  have parsedClaims := JoseClaimsRfc.validate_claims_parsed parser.JsonObjectInst doc payload
    recipient ws1.text checked text2 claimsRun
  replace h := JoseClaimsRfc.continue_inv h
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
  obtain ⟨verifiedIs, finalIs, _⟩ := h
  subst verifiedIs finalIs
  exists claims
  refine ⟨?_, ?_⟩
  · unfold JoseProtoSpec.RfcEd25519SignedJwtValidation JoseProtoSpec.ed25519FullyValidate
    exists vf.p, claimMembers, claimMembers
    refine ⟨?_, claimsObject, profile_resolves_unique jp.unique, ?_⟩
    · exists base64url vf.h, base64url vf.p, base64url vf.s, vf.h, vf.s, vf.members, vf.members
      refine ⟨base64url_no_dot vf.h, base64url_no_dot vf.p, base64url_no_dot vf.s, ?_⟩
      refine ⟨?_, decode64_base64url vf.h, vf.object, ?_⟩
      · rw [vf.onWire]
        simp [compact, signingInput]
      · refine ⟨profile_resolves_unique vf.unique, header_refines vf.grammar, ?_, ?_⟩
        · have crit := vf.grammar.crit
          cases critical <;> simp [CriticalChoice.Holds, CriticalProducer, crit]
        · refine ⟨decode64_base64url vf.p, decode64_base64url vf.s,
            by simp [DirectJwtContent, vf.grammar.cty], ?_⟩
          exact ⟨Or.inl vf.grammar.encoded, vf.grammar.alg, by simpa [signingInput] using vf.valid⟩
    · exact ⟨claimsGrammar, claimsValid⟩
  · exists payload, doc, claimMembers
    refine ⟨payloadTaken, by rw [payloadTaken]; exact compactValid, docRun, ?_⟩
    exact ⟨claimsObjectPayload, claimsGrammar, parsedClaims⟩

/-- Forward execution of `jwt.verify_compact_jwt` from its steps. -/
theorem verify_compact_jwt_of_parts {B P O V : Type} (impl : compact.Base64Url B)
    (parser : json.ParseObject P O) (verifier : jwt.VerifyEd25519 V)
    (wire expected : Slice U8) (key : Array U8 32#usize) (recipient : jwt.Recipient)
    (workspace : jwt.Workspace) (n : Usize) (final : jwt.Workspace)
    (back : jwt.Workspace → jwt.Workspace) (payload : Slice U8) (doc : O)
    (claims : jwt.RegisteredClaims) (text' : Slice U8)
    (hcompact : jwt.verify_compact impl parser verifier wire expected key workspace =
      ok (.Ok n, final, back))
    (hslice : core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨n⟩ final.payload = ok payload)
    (hparsed : parser.object payload final.json_limits = ok (.Ok doc))
    (hvalid : jwt.validate_claims parser.JsonObjectInst doc payload recipient final.text =
      ok (.Ok claims, text')) :
    ∃ final' back', jwt.verify_compact_jwt impl parser verifier wire expected key recipient
      workspace = ok (.Ok (jwt.VerifiedJwt.mk n claims), final', back') := by
  unfold jwt.verify_compact_jwt
  rw [hcompact]
  simp [core.result.Result.Insts.CoreOpsTry.branch, Slice.index_SliceIndexRangeToUsizeSliceInst,
    hslice, hparsed, hvalid]

end JoseJwtRfc
