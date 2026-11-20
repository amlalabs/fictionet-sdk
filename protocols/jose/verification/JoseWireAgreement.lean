module

public import JoseTypedCompact
public import JsonProtoSpec.IndexedAcceptance
import all JsonProtoSpec.Interface
import JsonProtoSpec.ParserReplay
import JsonProtoSpec.RfcRefinement

@[expose] public section

namespace JoseCodec

open Aeneas Aeneas.Std Result Wire fictionet_proto_json fictionet_proto_jose
open JsonProtoSpec.Runtime (IndexedValue inputByteArray profileLimits)
open JoseProtoSpec (Claims ClaimsGrammar ClaimsValidWithLeeway CompactValidation DirectJwtContent
  DirectSignedJwtValidation Equation HeaderGrammar base64url compact signingInput)

private theorem inputByteArray_eq (input : Slice U8) :
    inputByteArray input = (input.val.map fun byte => UInt8.ofNat byte.val).toByteArray := by
  simp [inputByteArray, JsonProtoSpec.Runtime.sourceSuffix]

/-- Project the independent JSON grammar's source-order object to JOSE
fields. The projection keeps all member occurrences and unescapes names. -/
def WireJsonObject (project : JsonProtoSpec.Value → JoseProtoSpec.Value)
    (wire : Bytes) (fields : JoseProtoSpec.Object) : Prop :=
  ∃ text tokens members,
    String.fromUTF8? (wire.map fun byte => UInt8.ofNat byte.val).toByteArray = some text ∧
    JsonProtoSpec.generalTokens text.toList = some tokens ∧
    JsonProtoSpec.Document tokens (.object members) ∧ fields = projectJsonMembers project members

/-- Bytes, rather than the parser's traversal order, determine a single
source-order field projection. -/
theorem WireJsonObject.unique {project : JsonProtoSpec.Value → JoseProtoSpec.Value}
    {wire : Bytes} {fields other : JoseProtoSpec.Object}
    (parsed : WireJsonObject project wire fields) (also : WireJsonObject project wire other) :
    fields = other := by
  obtain ⟨text, tokens, _, utf8, lexed, grammar, rfl⟩ := parsed
  obtain ⟨text', tokens', _, utf8', lexed', grammar', rfl⟩ := also
  cases Option.some.inj (utf8.symm.trans utf8')
  cases Option.some.inj (lexed.symm.trans lexed')
  cases JsonProtoSpec.document_unique grammar grammar'
  rfl

/-- All independent readings of the same claims bytes agree on the
registered claim values, including the order of audience strings. -/
theorem wire_claims_unambiguous {wire : Bytes} {fields other : JoseProtoSpec.Object} {a b : Claims}
    (parsed : WireJsonObject claimJsonValue wire fields) (also : WireJsonObject claimJsonValue wire other)
    (first : ClaimsGrammar fields a) (second : ClaimsGrammar other b) : a = b :=
  JoseProtoSpec.claims_unambiguous first ((parsed.unique also).symm ▸ second)

/-- The protected bytes have a single decoded `typ`, even when a member
name or its value uses JSON escapes. -/
theorem wire_header_type_unambiguous {wire firstType secondType : Bytes}
    {first second : JoseProtoSpec.Object}
    (parsed : WireJsonObject headerJsonValue wire first)
    (also : WireJsonObject headerJsonValue wire second)
    (checked : HeaderGrammar firstType first) (checkedAgain : HeaderGrammar secondType second) :
    firstType = secondType := by
  cases parsed.unique also
  have same := checked.2.2.2.1.symm.trans checkedAgain.2.2.2.1
  cases same
  rfl

/-- A translated JSON object and its independent wire reading agree up
to recursive object order. The wire reading satisfies the configured JSON
profile and represents the same RFC 8259 object. -/
theorem decoded_wire_members {capacity : Usize} {source : Slice U8} {limits : Limits}
    {document : Document capacity} {indexedMembers : List (List Char × JsonProtoSpec.Value)}
    (decoded : fictionet_proto_json.decode capacity source limits = ok (.Ok document))
    (indexed : IndexedValue source document.index 0#usize (.object indexedMembers)) :
    ∃ members,
      JsonProtoSpec.General (profileLimits limits capacity) (inputByteArray source) (.object members) ∧
      JsonProtoSpec.Equivalent (.object members) (.object indexedMembers) ∧
      (∃ rfc, JsonProtoSpec.Rfc.IJsonText (inputByteArray source) (.object rfc) ∧
        JsonProtoSpec.RfcMeaning (.object members) (.object rfc)) := by
  obtain ⟨wire, meaning, accepted, found, equivalent⟩ := JsonProtoSpec.Runtime.general_decode_accepts decoded
  cases found.unique indexed
  cases equivalent with
  | object order matching =>
    refine ⟨_, accepted, .object order matching, ?_⟩
    obtain ⟨rfc, text, agrees⟩ := JsonProtoSpec.accepts_refines_ijson accepted
    cases agrees with
    | object fields => exact ⟨_, text, .object fields⟩

/-- At the codec's boundary, the original wire satisfies the independent
JSON object grammar with the caller's configured limits. -/
abbrev BoundedWireObject (capacity : Usize) (limits : Limits) (source : Slice U8)
    (members : List (List Char × JsonProtoSpec.Value)) : Prop :=
  JsonProtoSpec.General (profileLimits limits capacity) (inputByteArray source) (.object members)

private theorem decode_wire_object {capacity : Usize} {source : Slice U8} {limits : Limits}
    {members : List (List Char × JsonProtoSpec.Value)}
    (accepted : BoundedWireObject capacity limits source members) :
    ∃ document : Document capacity, ∃ indexedMembers,
      fictionet_proto_json.decode capacity source limits = ok (.Ok document) ∧
      IndexedValue source document.index 0#usize (.object indexedMembers) ∧
      JsonProtoSpec.Equivalent (.object members) (.object indexedMembers) := by
  obtain ⟨document, _, decoded, indexed, same⟩ := JsonProtoSpec.Runtime.general_decode_complete accepted
  cases same with
  | object order matching => exact ⟨document, _, decoded, indexed, .object order matching⟩

/-- The indexed header predicate is equivalent to the independent wire
grammar and the same protected-field checks in source order. -/
theorem typed_header_iff_wire {capacity : Usize} {limits : Limits} {header : Slice U8}
    {expected : Bytes} :
    TypedHeader capacity limits expected header ↔
      ∃ members, BoundedWireObject capacity limits header members ∧
        HeaderGrammar expected (headerJsonMembers members) := by
  constructor
  · rintro ⟨_, _, decoded, indexed, grammar⟩
    obtain ⟨members, accepted, same, _⟩ := decoded_wire_members decoded indexed
    exact ⟨members, accepted, (header_json_grammar_equivalent same).mpr grammar⟩
  · rintro ⟨_, accepted, grammar⟩
    obtain ⟨document, indexedMembers, decoded, indexed, same⟩ := decode_wire_object accepted
    exact ⟨document, indexedMembers, decoded, indexed, (header_json_grammar_equivalent same).mp grammar⟩

/-- The indexed claims predicate is equivalent to the independent payload
grammar and the registered claim shapes in the wire object. -/
theorem typed_claims_iff_wire {capacity : Usize} {limits : Limits} {payload : Slice U8} :
    TypedClaims capacity limits payload ↔
      ∃ members claims, BoundedWireObject capacity limits payload members ∧
        ClaimsGrammar (claimJsonMembers members) claims := by
  constructor
  · rintro ⟨_, _, decoded, indexed, claims, grammar⟩
    obtain ⟨members, accepted, same, _⟩ := decoded_wire_members decoded indexed
    exact ⟨members, claims, accepted, (claims_json_grammar_equivalent same).mpr grammar⟩
  · rintro ⟨_, claims, accepted, grammar⟩
    obtain ⟨document, indexedMembers, decoded, indexed, same⟩ := decode_wire_object accepted
    exact ⟨document, indexedMembers, decoded, indexed, claims, (claims_json_grammar_equivalent same).mp grammar⟩

/-- Compact input accepted by the configured Ed25519 profile, stated
using the independent grammar and the exact received signing prefix. -/
def WireCompactJws (capacity : Usize) (workspace : jwt.Workspace) (equation : Equation)
    (expected key wire payload : Bytes) : Prop :=
  ∃ (header : Slice U8) (signature : Bytes), ∃ members,
    wire = compact base64url header.val payload signature ∧
    signature.length = 64 ∧ header.val.length ≤ workspace.header.val.length ∧
    payload.length ≤ workspace.payload.val.length ∧
    BoundedWireObject capacity workspace.json_limits header members ∧
    HeaderGrammar expected (headerJsonMembers members) ∧
    CryptoSpec.ed25519Verify equation.usesCofactor key
      (signingInput base64url header.val payload) signature = true

theorem typed_compact_iff_wire {capacity : Usize} {workspace : jwt.Workspace} {equation : Equation}
    {expected key wire payload : Bytes} :
    TypedCompactJws capacity workspace equation expected key wire payload ↔
      WireCompactJws capacity workspace equation expected key wire payload := by
  constructor
  · rintro ⟨header, signature, shape, length, headerRoom, payloadRoom, typed, verified⟩
    obtain ⟨members, accepted, grammar⟩ := typed_header_iff_wire.mp typed
    exact ⟨header, signature, members, shape, length, headerRoom, payloadRoom, accepted, grammar, verified⟩
  · rintro ⟨header, signature, members, shape, length, headerRoom, payloadRoom, accepted, grammar, verified⟩
    exact ⟨header, signature, shape, length, headerRoom, payloadRoom,
      typed_header_iff_wire.mpr ⟨members, accepted, grammar⟩, verified⟩

/-- The translated JWS entry point succeeds exactly for the configured
compact wire grammar and returns the original decoded payload and length. -/
theorem shared_jws_wire_acceptance {V : Type} (impl : jwt.VerifyEd25519 V) (equation : Equation)
    (verifier : VerifierAgreement impl equation) {capacity : Usize} {wire expected : Slice U8}
    {key : Array U8 32#usize} {workspace : jwt.Workspace} {n : Usize} {payload : Bytes}
    (ascii : JoseAsciiAgreement.IsAscii expected.val) :
    (∃ final restore, jwt.verify_jws capacity impl wire expected key workspace =
      ok (.Ok n, final, restore) ∧ final.payload.val.take n.val = payload) ↔
    WireCompactJws capacity workspace equation expected.val key.val wire.val payload ∧
      n.val = payload.length :=
  (shared_typed_jws_acceptance impl equation verifier ascii).trans (and_congr_left' typed_compact_iff_wire)

/-- The translated JWT entry point succeeds exactly for the configured
compact wire grammar and an independent JSON object with registered claim shapes. -/
theorem shared_jwt_wire_acceptance {V : Type} (impl : jwt.VerifyEd25519 V) (equation : Equation)
    (verifier : VerifierAgreement impl equation) {capacity : Usize} {wire expected payload : Slice U8}
    {key : Array U8 32#usize} {workspace : jwt.Workspace} {n : Usize}
    (ascii : JoseAsciiAgreement.IsAscii expected.val) :
    (∃ spans final restore, jwt.verify_jwt capacity impl wire expected key workspace =
      ok (.Ok ⟨n, spans⟩, final, restore) ∧ final.payload.val.take n.val = payload.val) ↔
    WireCompactJws capacity workspace equation expected.val key.val wire.val payload.val ∧
      n.val = payload.val.length ∧
      ∃ members claims, BoundedWireObject capacity workspace.json_limits payload members ∧
        ClaimsGrammar (claimJsonMembers members) claims :=
  (shared_typed_jwt_acceptance impl equation verifier ascii).trans
    (and_congr typed_compact_iff_wire (and_congr_right' typed_claims_iff_wire))

/-- The translated JWK decoder succeeds exactly for the configured wire
object and its typed OKP fields, with the specified public key and seed. -/
theorem shared_jwk_wire_acceptance {capacity : Usize} {source : Slice U8} {limits : Limits}
    {raw : Bytes} {seed : Option Bytes} :
    (∃ key, jwk.decode_jwk capacity source limits = ok (.Ok key) ∧ key.public.x.val = raw ∧
      key.d.map Array.val = seed) ↔
    ∃ members, BoundedWireObject capacity limits source members ∧
      JoseProtoSpec.JwkGrammar base64url (headerJsonMembers members) raw seed := by
  rw [shared_typed_jwk_acceptance]
  constructor
  · rintro ⟨_, _, decoded, indexed, grammar⟩
    obtain ⟨members, accepted, same, _⟩ := decoded_wire_members decoded indexed
    exact ⟨members, accepted, (jwk_json_grammar_equivalent same).mpr grammar⟩
  · rintro ⟨_, accepted, grammar⟩
    obtain ⟨document, indexedMembers, decoded, indexed, same⟩ := decode_wire_object accepted
    exact ⟨document, indexedMembers, decoded, indexed, (jwk_json_grammar_equivalent same).mp grammar⟩

/-- The public reader has the same wire grammar with an absent seed. -/
theorem shared_public_jwk_wire_acceptance {capacity : Usize} {source : Slice U8} {limits : Limits}
    {raw : Bytes} :
    (∃ key, jwk.decode_public_jwk capacity source limits = ok (.Ok key) ∧ key.x.val = raw) ↔
    ∃ members, BoundedWireObject capacity limits source members ∧
      JoseProtoSpec.JwkGrammar base64url (headerJsonMembers members) raw none :=
  shared_typed_public_jwk_acceptance.trans
    (shared_typed_jwk_acceptance.symm.trans (shared_jwk_wire_acceptance (seed := none)))

private theorem wire_json_object {capacity : Usize} {source : Slice U8} {limits : Limits}
    {members : List (List Char × JsonProtoSpec.Value)}
    (accepted : JsonProtoSpec.General (profileLimits limits capacity) (inputByteArray source) (.object members))
    (project : JsonProtoSpec.Value → JoseProtoSpec.Value) :
    WireJsonObject project source.val (projectJsonMembers project members) := by
  obtain ⟨_, text, tokens, utf8, lexed, grammar, _⟩ := accepted
  exact ⟨text, tokens, members, by simpa only [← inputByteArray_eq source] using utf8,
    lexed, grammar, rfl⟩

private theorem typed_compact_wire_header {capacity : Usize} {workspace : jwt.Workspace}
    {equation : Equation} {expected key wire payload : Bytes}
    (accepted : TypedCompactJws capacity workspace equation expected key wire payload) :
    ∃ header signature fields,
      wire = compact base64url header payload signature ∧
      WireJsonObject headerJsonValue header fields ∧ HeaderGrammar expected fields ∧
      CryptoSpec.ed25519Verify equation.usesCofactor key
        (signingInput base64url header payload) signature = true := by
  obtain ⟨header, signature, members, shape, _, _, _, source, grammar, verdict⟩ :=
    typed_compact_iff_wire.mp accepted
  exact ⟨header.val, signature, headerJsonMembers members, shape, wire_json_object source _, grammar, verdict⟩

private theorem compact_validation_of_wire {wire header payload signature expected : Bytes}
    {fields : JoseProtoSpec.Object} {validate : JoseProtoSpec.Object → Bytes → Bytes → Prop}
    (shape : wire = compact base64url header payload signature)
    (source : WireJsonObject headerJsonValue header fields) (grammar : HeaderGrammar expected fields)
    (verdict : validate fields (signingInput base64url header payload) signature) :
    CompactValidation (fun encoded bytes => encoded = base64url bytes) (WireJsonObject headerJsonValue)
      .reject (· = JoseProtoSpec.utf8 "Ed25519") (fun _ => False) validate wire payload :=
  ⟨base64url header, base64url payload, base64url signature, header, signature, fields, fields,
    JoseProtoSpec.base64url_no_dot _, JoseProtoSpec.base64url_no_dot _, JoseProtoSpec.base64url_no_dot _,
    shape, rfl, source, JoseProtoSpec.profile_resolves_unique grammar.1,
    JoseProtoSpec.header_refines grammar, rfl, rfl, verdict⟩

/-- Typed compact acceptance establishes RFC 7515 recipient validation
using the independent protected-object grammar on the received bytes. -/
theorem typed_compact_wire_refines {capacity : Usize} {workspace : jwt.Workspace}
    {equation : Equation} {expected key wire payload : Bytes}
    (accepted : TypedCompactJws capacity workspace equation expected key wire payload) :
    CompactValidation (fun encoded bytes => encoded = base64url bytes) (WireJsonObject headerJsonValue)
      .reject (· = JoseProtoSpec.utf8 "Ed25519") (fun _ => False)
      (fun _ message signature =>
        CryptoSpec.ed25519Verify equation.usesCofactor key message signature = true) wire payload := by
  obtain ⟨_, _, _, shape, source, grammar, verified⟩ := typed_compact_wire_header accepted
  exact compact_validation_of_wire shape source grammar (validate := fun _ message signature =>
    CryptoSpec.ed25519Verify equation.usesCofactor key message signature = true) verified

/-- A successful translated JWT read supplies the independent protected
and claims objects. That token satisfies the RFC direct signed recipient
relation when the application selects direct dispatch and validates its claims. -/
theorem shared_verified_jwt_wire_refines {V : Type} (impl : jwt.VerifyEd25519 V) (equation : Equation)
    (verifier : VerifierAgreement impl equation) {capacity : Usize} {wire expected payload : Slice U8}
    {key : Array U8 32#usize} {workspace : jwt.Workspace} {n : Usize}
    (ascii : JoseAsciiAgreement.IsAscii expected.val)
    (verified : ∃ spans final restore, jwt.verify_jwt capacity impl wire expected key workspace =
      ok (.Ok ⟨n, spans⟩, final, restore) ∧ final.payload.val.take n.val = payload.val) :
    ∃ rawHeader signature header fields claims,
      wire.val = compact base64url rawHeader payload.val signature ∧
      WireJsonObject headerJsonValue rawHeader header ∧ HeaderGrammar expected.val header ∧
      WireJsonObject claimJsonValue payload.val fields ∧ ClaimsGrammar fields claims ∧
      ∀ (uri3986 : Bytes → Prop) (recipient : Bytes) (now expLeeway nbfLeeway : Rat),
        DirectJwtContent header → ClaimsValidWithLeeway uri3986 recipient now expLeeway nbfLeeway claims →
        DirectSignedJwtValidation (fun encoded bytes => encoded = base64url bytes)
          (WireJsonObject headerJsonValue) (WireJsonObject claimJsonValue)
          .reject .reject (· = JoseProtoSpec.utf8 "Ed25519") (fun _ => False)
          (fun _ message signature =>
            CryptoSpec.ed25519Verify equation.usesCofactor key.val message signature = true)
          uri3986 recipient now expLeeway nbfLeeway wire.val claims := by
  obtain ⟨typed, _, typedClaims⟩ :=
    (shared_typed_jwt_acceptance impl equation verifier ascii).mp verified
  obtain ⟨rawHeader, signature, header, shape, source, grammar, verdict⟩ := typed_compact_wire_header typed
  obtain ⟨_, claims, accepted, claimGrammar⟩ := typed_claims_iff_wire.mp typedClaims
  have fields := wire_json_object accepted claimJsonValue
  refine ⟨rawHeader, signature, header, _, claims, shape, source, grammar, fields, claimGrammar,
    fun _ _ _ _ _ direct policy => ⟨payload.val, _, _, ?_, fields,
      JoseProtoSpec.profile_resolves_unique claimGrammar.1, claimGrammar, policy⟩⟩
  exact compact_validation_of_wire shape source grammar (validate := fun fields message sig =>
    DirectJwtContent fields ∧ CryptoSpec.ed25519Verify equation.usesCofactor key.val message sig = true)
    ⟨direct, verdict⟩

/-- A successful translated JWK read refines RFC 7517 §4 JWK validation
with duplicate refusal on the independently parsed source object. The
resolved members are the Ed25519 OKP grammar, including the optional seed. -/
theorem shared_decoded_jwk_wire_refines {capacity : Usize} {source : Slice U8} {limits : Limits}
    {key : jwk.Jwk} (decoded : jwk.decode_jwk capacity source limits = ok (.Ok key)) :
    ∃ fields, WireJsonObject headerJsonValue source.val fields ∧
      JoseProtoSpec.JwkValidation .reject base64url fields key.public.x.val (key.d.map Array.val) := by
  obtain ⟨_, accepted, grammar⟩ := shared_jwk_wire_acceptance.mp ⟨key, decoded, rfl, rfl⟩
  exact ⟨_, wire_json_object accepted _, JoseProtoSpec.jwk_validation_refines grammar⟩

end JoseCodec
