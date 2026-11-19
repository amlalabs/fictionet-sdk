module

public import JoseJsonWire

@[expose] public section

namespace JoseCodec

open Aeneas Aeneas.Std Result Wire fictionet_proto_json fictionet_proto_jose
open JsonProtoSpec.Runtime (IndexedValue bind_returns)
open JoseProtoSpec (Equation HeaderGrammar base64url compact signingInput)

private theorem successful_jws_stages {V : Type} {impl : jwt.VerifyEd25519 V} {capacity : Usize}
    {wire expected : Slice U8} {key : Array U8 32#usize} {workspace final : jwt.Workspace}
    {n : Usize} {restore : jwt.Workspace → jwt.Workspace}
    (verified : jwt.verify_jws capacity impl wire expected key workspace = ok (.Ok n, final, restore)) :
    ∃ (decoded : fictionet_proto_jose.compact.DecodedJws), ∃ outHeader outPayload header doc,
      fictionet_proto_jose.compact.decode_jws sharedBase64 wire workspace.header workspace.payload =
        ok (.Ok decoded, outHeader, outPayload) ∧
      core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨decoded.header_bytes⟩ outHeader = ok header ∧
      indexed.object capacity header workspace.json_limits = ok (.Ok doc) ∧
      n = decoded.payload_bytes ∧ final = {workspace with header := outHeader, payload := outPayload} := by
  unfold jwt.verify_jws at verified
  obtain ⟨⟨decoded, outHeader, outPayload⟩, decodeRun, verified⟩ :=
    (bind_returns _ _ _).mp verified
  simp only [uncurry_apply_pair] at verified
  cases decoded with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at verified
  | Ok decoded =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      Slice.index_SliceIndexRangeToUsizeSliceInst] at verified
    obtain ⟨header, prefixRead, verified⟩ := (bind_returns _ _ _).mp verified
    obtain ⟨parsed, parsedRun, verified⟩ := (bind_returns _ _ _).mp verified
    cases parsed with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at verified
    | Ok doc =>
      simp only [bind_ok] at verified
      obtain ⟨checked, _, verified⟩ := (bind_returns _ _ _).mp verified
      cases checked with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at verified
      | Ok done =>
        simp only [bind_ok] at verified
        obtain ⟨_, _, verified⟩ := (bind_returns _ _ _).mp verified
        obtain ⟨verdict, _, verified⟩ := (bind_returns _ _ _).mp verified
        cases verdict with
        | Invalid => cases ok_injective verified
        | Valid =>
          have returned := ok_injective verified
          exact ⟨decoded, outHeader, outPayload, header, doc, decodeRun, prefixRead, parsedRun,
            (core.result.Result.Ok.inj (congrArg Prod.fst returned)).symm,
            (congrArg (fun triple => triple.2.1) returned).symm⟩

private theorem written_prefix {before after : Slice U8} {n : Usize} {raw : Bytes}
    (length : n.val = raw.length)
    (written : after.val = raw ++ before.val.drop n.val) :
    ∃ part : Slice U8, core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨n⟩ after = ok part ∧
      part.val = raw := by
  have within : n.val ≤ after.val.length := by
    simp [written, length]
  obtain ⟨part, retrieved, view, _⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨n⟩ after within)
  change part.val = after.val.slice 0 n.val at view
  refine ⟨part, retrieved, ?_⟩
  simp [view, written, length, List.slice]

/-- The configured JSON layer returns an object whose protected members
meet the typed Ed25519 rules. -/
def TypedHeader (capacity : Usize) (limits : Limits) (expected : Bytes) (header : Slice U8) : Prop :=
  ∃ document : Document capacity, ∃ members,
    fictionet_proto_json.decode capacity header limits = ok (.Ok document) ∧
    IndexedValue header document.index 0#usize (.object members) ∧
    HeaderGrammar expected (headerJsonMembers members)

/-- A compact JWS admitted by the bounded typed JOSE interface. The
protected header uses the shared indexed JSON semantics. -/
def TypedCompactJws (capacity : Usize) (workspace : jwt.Workspace) (equation : Equation)
    (expected key wire payload : Bytes) : Prop :=
  ∃ (header : Slice U8) (signature : Bytes),
    wire = compact base64url header.val payload signature ∧
    signature.length = 64 ∧ header.val.length ≤ workspace.header.val.length ∧
    payload.length ≤ workspace.payload.val.length ∧
    TypedHeader capacity workspace.json_limits expected header ∧
    CryptoSpec.ed25519Verify equation.usesCofactor key
      (signingInput base64url header.val payload) signature = true

/-- The translated verification entry point accepts exactly the configured
typed compact envelope and returns its decoded payload length and bytes.
The proof uses core's verdict on the exact received signing input. -/
theorem shared_typed_jws_acceptance {V : Type} (impl : jwt.VerifyEd25519 V) (equation : Equation)
    (verifier : VerifierAgreement impl equation) {capacity : Usize} {wire expected : Slice U8}
    {key : Array U8 32#usize} {workspace : jwt.Workspace} {n : Usize} {payload : Bytes}
    (ascii : JoseAsciiAgreement.IsAscii expected.val) :
    (∃ final restore, jwt.verify_jws capacity impl wire expected key workspace =
      ok (.Ok n, final, restore) ∧ final.payload.val.take n.val = payload) ↔
    TypedCompactJws capacity workspace equation expected.val key.val wire.val payload ∧
      n.val = payload.length := by
  constructor
  · rintro ⟨final, restore, verified, output⟩
    obtain ⟨decoded, outHeader, outPayload, header, doc, accepted, prefixRead, parsed, rfl, rfl⟩ :=
      successful_jws_stages verified
    obtain ⟨h, p, s, shape, hLen, hFits, pLen, pFits, sig, sigLen, hBytes, pBytes⟩ :=
      translated_decode_sound sharedBase64 base64url shared_decodesOnly64 wire workspace.header workspace.payload
        decoded outHeader outPayload accepted
    obtain ⟨again, _, _, againRun, _, _, _, signed, _, _, _, _⟩ :=
      translated_decode_compact sharedBase64 base64url shared_decodes64 JoseProtoSpec.base64url_no_dot
        h p s wire workspace.header workspace.payload shape sigLen hFits pFits
    have sameDecoded : again = decoded :=
      core.result.Result.Ok.inj (congrArg Prod.fst (ok_injective (againRun.symm.trans accepted)))
    subst again
    obtain ⟨exactHeader, getHeader, headerVal⟩ := written_prefix hLen hBytes
    have headerEq : header = exactHeader := ok_injective (prefixRead.symm.trans getHeader)
    subst exactHeader
    change outPayload.val.take decoded.payload_bytes.val = payload at output
    rw [pBytes, List.take_left' pLen.symm] at output
    subst p
    obtain ⟨document, members, decodedHeader, meaning, agreement⟩ :=
      snapshot_json_verify_jws impl equation verifier accepted prefixRead parsed ascii
    obtain ⟨grammar, valid⟩ := agreement.mp ⟨_, _, verified⟩
    rw [signed, sig, ← headerVal] at valid
    rw [← headerVal] at shape hFits
    exact ⟨⟨header, s, shape, sigLen, hFits, pFits, ⟨document, members, decodedHeader, meaning, grammar⟩,
      valid⟩, pLen⟩
  · rintro ⟨⟨header, signature, shape, sigLen, hFits, pFits, ⟨document, members, parsed, meaning, grammar⟩,
      valid⟩, nLen⟩
    obtain ⟨decoded, outHeader, outPayload, accepted, hLen, pLen, sig, signed, hBytes, pBytes, _, _⟩ :=
      translated_decode_compact sharedBase64 base64url shared_decodes64 JoseProtoSpec.base64url_no_dot
        header.val payload signature wire workspace.header workspace.payload shape sigLen hFits pFits
    obtain ⟨exactHeader, prefixRead, headerVal⟩ := written_prefix hLen hBytes
    have sameHeader : exactHeader = header := Slice.ext _ _ headerVal
    subst exactHeader
    obtain ⟨doc, parsedObject⟩ := translated_object_of_meaning parsed meaning
    obtain ⟨document', members', parsed', meaning', agreement⟩ :=
      snapshot_json_verify_jws impl equation verifier accepted prefixRead parsedObject ascii
    have sameMembers := decoded_object_members_unique parsed' parsed meaning' meaning
    subst members'
    obtain ⟨final, restore, verified⟩ := agreement.mpr ⟨grammar, by rw [signed, sig]; exact valid⟩
    obtain ⟨again, h, p, _, _, againRun, _, _, _, finalShape⟩ := successful_jws_stages verified
    have sameDecode := ok_injective (againRun.symm.trans accepted)
    have hp : p = outPayload := congrArg (fun triple => triple.2.2) sameDecode
    subst p
    have sameN : n = decoded.payload_bytes := UScalar.eq_of_val_eq (nLen.trans pLen.symm)
    subst n
    refine ⟨final, restore, verified, ?_⟩
    rw [finalShape]
    change outPayload.val.take decoded.payload_bytes.val = payload
    rw [pBytes, List.take_left' pLen.symm]

private theorem typed_compact_refines_with_check {capacity : Usize} {workspace : jwt.Workspace}
    {equation : Equation}
    {expected key wire payload : Bytes} {protectedObject : Bytes → JoseProtoSpec.Object → Prop}
    {validate : JoseProtoSpec.Object → Bytes → Bytes → Prop}
    (jsonRefines : ∀ header (document : Document capacity) members,
      fictionet_proto_json.decode capacity header workspace.json_limits = ok (.Ok document) →
      IndexedValue header document.index 0#usize (.object members) →
      protectedObject header.val (headerJsonMembers members))
    (checked : ∀ (header : Slice U8) (signature : Bytes) (document : Document capacity) members,
      wire = compact base64url header.val payload signature →
      fictionet_proto_json.decode capacity header workspace.json_limits = ok (.Ok document) →
      IndexedValue header document.index 0#usize (.object members) →
      CryptoSpec.ed25519Verify equation.usesCofactor key
        (signingInput base64url header.val payload) signature = true →
      validate (headerJsonMembers members) (signingInput base64url header.val payload) signature)
    (accepted : TypedCompactJws capacity workspace equation expected key wire payload) :
    JoseProtoSpec.CompactValidation (fun encoded bytes => encoded = base64url bytes) protectedObject
      .reject (· = JoseProtoSpec.utf8 "Ed25519") (fun _ => False) validate wire payload := by
  obtain ⟨header, signature, shape, _, _, _, ⟨document, indexedMembers, parsed, meaning, grammar⟩,
    verified⟩ := accepted
  let members := headerJsonMembers indexedMembers
  refine ⟨base64url header.val, base64url payload, base64url signature, header.val, signature,
    members, members, JoseProtoSpec.base64url_no_dot _, JoseProtoSpec.base64url_no_dot _,
    JoseProtoSpec.base64url_no_dot _, shape, rfl, jsonRefines _ document _ parsed meaning,
    JoseProtoSpec.profile_resolves_unique grammar.1, JoseProtoSpec.header_refines grammar, rfl, rfl,
    checked _ _ _ _ shape parsed meaning verified⟩

/-- Agreement at the JSON boundary supplies the protected object in RFC
7515 compact recipient validation. The signing prefix comes from the
canonical envelope and core's selected verification equation. -/
theorem typed_compact_refines {capacity : Usize} {workspace : jwt.Workspace} {equation : Equation}
    {expected key wire payload : Bytes} {protectedObject : Bytes → JoseProtoSpec.Object → Prop}
    (jsonRefines : ∀ header (document : Document capacity) members,
      fictionet_proto_json.decode capacity header workspace.json_limits = ok (.Ok document) →
      IndexedValue header document.index 0#usize (.object members) →
      protectedObject header.val (headerJsonMembers members))
    (accepted : TypedCompactJws capacity workspace equation expected key wire payload) :
    JoseProtoSpec.CompactValidation (fun encoded bytes => encoded = base64url bytes) protectedObject
      .reject (· = JoseProtoSpec.utf8 "Ed25519") (fun _ => False)
      (fun _ message signature =>
        CryptoSpec.ed25519Verify equation.usesCofactor key message signature = true) wire payload :=
  typed_compact_refines_with_check jsonRefines (fun _ _ _ _ _ _ _ verified => verified) accepted

private theorem successful_jwt_stages {V : Type} {impl : jwt.VerifyEd25519 V} {capacity : Usize}
    {wire expected : Slice U8} {key : Array U8 32#usize} {workspace final : jwt.Workspace}
    {n : Usize} {spans : jwt.RegisteredClaims} {restore : jwt.Workspace → jwt.Workspace}
    (verified : jwt.verify_jwt capacity impl wire expected key workspace =
      ok (.Ok ⟨n, spans⟩, final, restore)) :
    ∃ returned back payload doc,
      jwt.verify_jws capacity impl wire expected key workspace = ok (.Ok n, returned, back) ∧
      core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨n⟩ returned.payload = ok payload ∧
      indexed.object capacity payload returned.json_limits = ok (.Ok doc) ∧ final = returned := by
  unfold jwt.verify_jwt at verified
  obtain ⟨⟨verifiedJws, returned, back⟩, jwsRun, verified⟩ := (bind_returns _ _ _).mp verified
  simp only [uncurry_apply_pair] at verified
  cases verifiedJws with
  | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at verified
  | Ok length =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      Slice.index_SliceIndexRangeToUsizeSliceInst] at verified
    obtain ⟨payload, prefixRead, verified⟩ := (bind_returns _ _ _).mp verified
    obtain ⟨parsed, parsedRun, verified⟩ := (bind_returns _ _ _).mp verified
    cases parsed with
    | Err err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at verified
    | Ok doc =>
      simp only [bind_ok] at verified
      obtain ⟨checked, _, verified⟩ := (bind_returns _ _ _).mp verified
      cases checked with
      | Err err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at verified
      | Ok decodedSpans =>
        simp only [bind_ok] at verified
        have returnedValues := ok_injective verified
        have returnedJwt := core.result.Result.Ok.inj (congrArg Prod.fst returnedValues)
        have same : length = n := congrArg jwt.VerifiedJwt.payload_bytes returnedJwt
        subst length
        exact ⟨returned, back, payload, doc, jwsRun, prefixRead, parsedRun,
          (congrArg (fun triple => triple.2.1) returnedValues).symm⟩

private theorem returned_limits {V : Type} {impl : jwt.VerifyEd25519 V} {capacity : Usize}
    {wire expected : Slice U8} {key : Array U8 32#usize} {workspace returned : jwt.Workspace}
    {n : Usize} {back : jwt.Workspace → jwt.Workspace}
    (verified : jwt.verify_jws capacity impl wire expected key workspace = ok (.Ok n, returned, back)) :
    returned.json_limits = workspace.json_limits := by
  obtain ⟨_, _, _, _, _, _, _, _, _, result⟩ := successful_jws_stages verified
  rw [result]

private theorem prefix_of_take {buffer raw : Slice U8} {n : Usize}
    (length : n.val = raw.val.length) (value : buffer.val.take n.val = raw.val) :
    core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨n⟩ buffer = ok raw := by
  have written : buffer.val = raw.val ++ buffer.val.drop n.val := by
    rw [← value, List.take_append_drop]
  obtain ⟨part, read, matchesRaw⟩ := written_prefix length written
  rw [Slice.ext _ _ matchesRaw] at read
  exact read

/-- The decoded payload is a shared JSON object with the registered
claim shapes. The application validates the resulting claim values. -/
def TypedClaims (capacity : Usize) (limits : Limits) (payload : Slice U8) : Prop :=
  ∃ document : Document capacity, ∃ members,
    fictionet_proto_json.decode capacity payload limits = ok (.Ok document) ∧
    IndexedValue payload document.index 0#usize (.object members) ∧
    ∃ claims, JoseProtoSpec.ClaimsGrammar (claimJsonMembers members) claims

/-- The translated JWT entry point accepts exactly the typed compact JWS
whose payload has the configured shared JSON meaning and claim shapes. -/
theorem shared_typed_jwt_acceptance {V : Type} (impl : jwt.VerifyEd25519 V) (equation : Equation)
    (verifier : VerifierAgreement impl equation) {capacity : Usize} {wire expected payload : Slice U8}
    {key : Array U8 32#usize} {workspace : jwt.Workspace} {n : Usize}
    (ascii : JoseAsciiAgreement.IsAscii expected.val) :
    (∃ spans final restore, jwt.verify_jwt capacity impl wire expected key workspace =
      ok (.Ok ⟨n, spans⟩, final, restore) ∧ final.payload.val.take n.val = payload.val) ↔
    TypedCompactJws capacity workspace equation expected.val key.val wire.val payload.val ∧
      n.val = payload.val.length ∧ TypedClaims capacity workspace.json_limits payload := by
  constructor
  · rintro ⟨spans, final, restore, verified, output⟩
    obtain ⟨returned, back, actual, doc, jwsRun, read, parsed, finalShape⟩ := successful_jwt_stages verified
    subst final
    obtain ⟨typed, length⟩ := (shared_typed_jws_acceptance impl equation verifier ascii).mp
      ⟨returned, back, jwsRun, output⟩
    have same : actual = payload := ok_injective (read.symm.trans (prefix_of_take length output))
    subst actual
    obtain ⟨document, members, decoded, meaning, grammar⟩ := snapshot_json_verify_jwt impl jwsRun read parsed
    obtain ⟨claims, valid⟩ := grammar.mp ⟨spans, returned, restore, verified⟩
    rw [returned_limits jwsRun] at decoded
    exact ⟨typed, length, document, members, decoded, meaning, claims, valid⟩
  · rintro ⟨typed, length, document, members, decoded, meaning, claims, valid⟩
    obtain ⟨returned, back, jwsRun, output⟩ := (shared_typed_jws_acceptance impl equation verifier ascii).mpr
      ⟨typed, length⟩
    have read := prefix_of_take length output
    rw [← returned_limits jwsRun] at decoded
    obtain ⟨doc, parsed⟩ := translated_object_of_meaning decoded meaning
    obtain ⟨document', members', decoded', meaning', grammar⟩ := snapshot_json_verify_jwt impl jwsRun read parsed
    have sameMembers := decoded_object_members_unique decoded' decoded meaning' meaning
    subst members'
    obtain ⟨spans, final, restore, verified⟩ := grammar.mpr ⟨claims, valid⟩
    obtain ⟨again, _, _, _, sameJws, _, _, finalShape⟩ := successful_jwt_stages verified
    have sameWorkspace : again = returned := congrArg (fun result => result.2.1)
      (ok_injective (sameJws.symm.trans jwsRun))
    rw [sameWorkspace] at finalShape
    exact ⟨spans, final, restore, verified, finalShape.symm ▸ output⟩

/-- Each span returned by the translated JWT entry point refers to the
value with that decoded name in the actual returned payload prefix. -/
theorem shared_verified_claim_spans {V : Type} (impl : jwt.VerifyEd25519 V) {capacity : Usize}
    {wire expected : Slice U8} {key : Array U8 32#usize} {workspace final : jwt.Workspace}
    {restore : jwt.Workspace → jwt.Workspace} {n : Usize} {spans : jwt.RegisteredClaims}
    (verified : jwt.verify_jwt capacity impl wire expected key workspace = ok (.Ok ⟨n, spans⟩, final, restore)) :
    ∃ (payload : Slice U8) (doc : indexed.IndexedObject capacity),
      core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨n⟩ final.payload = ok payload ∧
      indexed.object capacity payload workspace.json_limits = ok (.Ok doc) ∧
      ClaimSpans (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity)
        doc payload (indexedClaimRange doc) spans := by
  obtain ⟨returned, back, payload, doc, jwsRun, prefixRead, parsed, finalShape⟩ := successful_jwt_stages verified
  have parsedClaims := translated_verify_jwt_claim_spans impl jwsRun prefixRead parsed verified
  rw [finalShape]
  refine ⟨payload, doc, prefixRead, returned_limits jwsRun ▸ parsed, ?_⟩
  obtain ⟨children, arrays, ⟨_, _, found, object, first, chain, parents, unique⟩, arrayChildren⟩ := snapshot_chains parsed
  have names := snapshot_member_spans parsed found object parents
  have countFits := (snapshot_lexemes parsed).1
  let value := claimValue doc payload arrays
  apply translated_parse_claim_spans _ doc payload
    (children.map fun entry => (spanText payload entry.2.name, value entry.1)) value (indexedClaimRange doc)
  · simpa [JoseProtoSpec.NamesUnique, List.map_map, Function.comp_def] using unique
  · intro fieldName ascii
    exact JoseIndexedAgreement.member_lookup doc countFits payload fieldName
      (fun node => spanText payload node.name) value found first chain
      (JoseIndexedAgreement.MemberNames.of_decoded ascii
        (fun entry present => ⟨(names entry present).1, (names entry present).2.1⟩)
        (fun entry present => (names entry present).2.2))
  · exact indexed_claim_shapes doc countFits value (snapshot_claim_values parsed arrayChildren)
  · exact parsedClaims

/-- The typed compact envelope and the projected claims refine the RFC's
direct signed JWT recipient path once both JSON boundaries agree and the
recipient has applied nested dispatch and its claims policy. -/
theorem typed_jwt_refines {capacity : Usize} {workspace : jwt.Workspace} {equation : Equation}
    {expected key wire : Bytes} {payload : Slice U8}
    {protectedObject claimsObject : Bytes → JoseProtoSpec.Object → Prop}
    {uri3986 : Bytes → Prop} {recipient : Bytes} {now expLeeway nbfLeeway : Rat}
    (headerRefines : ∀ header (document : Document capacity) members,
      fictionet_proto_json.decode capacity header workspace.json_limits = ok (.Ok document) →
      IndexedValue header document.index 0#usize (.object members) →
      protectedObject header.val (headerJsonMembers members))
    (claimsRefine : ∀ (document : Document capacity) members,
      fictionet_proto_json.decode capacity payload workspace.json_limits = ok (.Ok document) →
      IndexedValue payload document.index 0#usize (.object members) →
      claimsObject payload.val (claimJsonMembers members))
    (direct : ∀ (header : Slice U8) (signature : Bytes) (document : Document capacity) members,
      wire = compact base64url header.val payload.val signature →
      fictionet_proto_json.decode capacity header workspace.json_limits = ok (.Ok document) →
      IndexedValue header document.index 0#usize (.object members) →
      JoseProtoSpec.DirectJwtContent (headerJsonMembers members))
    (policy : ∀ members claims, claimsObject payload.val members →
      JoseProtoSpec.ClaimsGrammar members claims →
      JoseProtoSpec.ClaimsValidWithLeeway uri3986 recipient now expLeeway nbfLeeway claims)
    (accepted : TypedCompactJws capacity workspace equation expected key wire payload.val)
    (projected : TypedClaims capacity workspace.json_limits payload) :
    ∃ claims, JoseProtoSpec.DirectSignedJwtValidation
      (fun encoded bytes => encoded = base64url bytes) protectedObject claimsObject
      .reject .reject (· = JoseProtoSpec.utf8 "Ed25519") (fun _ => False)
      (fun _ message signature =>
        CryptoSpec.ed25519Verify equation.usesCofactor key message signature = true)
      uri3986 recipient now expLeeway nbfLeeway wire claims := by
  obtain ⟨document, members, parsed, meaning, claims, grammar⟩ := projected
  have jsonClaims := claimsRefine document members parsed meaning
  refine ⟨claims, payload.val, claimJsonMembers members, claimJsonMembers members, ?_, jsonClaims,
    JoseProtoSpec.profile_resolves_unique grammar.1, grammar, policy _ _ jsonClaims grammar⟩
  exact typed_compact_refines_with_check headerRefines
    (fun header signature doc fields shape decoded indexed verified =>
      ⟨direct header signature doc fields shape decoded indexed, verified⟩) accepted

end JoseCodec
