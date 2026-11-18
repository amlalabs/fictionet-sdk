module

public import JoseTypedCompact
public import JsonProtoSpec.IndexedAcceptance
import all JsonProtoSpec.Interface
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
  obtain ⟨header, signature, shape, _, _, _, ⟨_, _, decoded, indexed, grammar⟩, verdict⟩ := accepted
  obtain ⟨members, source, same, _⟩ := decoded_wire_members decoded indexed
  exact ⟨header.val, signature, headerJsonMembers members, shape, wire_json_object source _,
    (header_json_grammar_equivalent same).mpr grammar, verdict⟩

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
  obtain ⟨typed, _, _, _, decoded, indexed, claims, projected⟩ :=
    (shared_typed_jwt_acceptance impl equation verifier ascii).mp verified
  obtain ⟨rawHeader, signature, header, shape, source, grammar, verdict⟩ := typed_compact_wire_header typed
  obtain ⟨members, accepted, same, _⟩ := decoded_wire_members decoded indexed
  have fields := wire_json_object accepted claimJsonValue
  have claimGrammar := (claims_json_grammar_equivalent same).mpr projected
  refine ⟨rawHeader, signature, header, _, claims, shape, source, grammar, fields, claimGrammar,
    fun _ _ _ _ _ direct policy => ⟨payload.val, _, _, ?_, fields,
      JoseProtoSpec.profile_resolves_unique claimGrammar.1, claimGrammar, policy⟩⟩
  exact compact_validation_of_wire shape source grammar (validate := fun fields message sig =>
    DirectJwtContent fields ∧ CryptoSpec.ed25519Verify equation.usesCofactor key.val message sig = true)
    ⟨direct, verdict⟩

/-- A successful translated JWK read refines the Ed25519 OKP grammar on
the independently parsed source object, including the optional seed. -/
theorem shared_decoded_jwk_wire_refines {capacity : Usize} {source : Slice U8} {limits : Limits}
    {key : jwk.Jwk} (decoded : jwk.decode_jwk capacity source limits = ok (.Ok key)) :
    ∃ fields, WireJsonObject headerJsonValue source.val fields ∧
      JoseProtoSpec.Ed25519Okp base64url fields key.public.x.val (key.d.map Array.val) := by
  obtain ⟨_, _, parsed, indexed, grammar⟩ := shared_typed_jwk_acceptance.mp ⟨key, decoded, rfl, rfl⟩
  obtain ⟨_, accepted, same, _⟩ := decoded_wire_members parsed indexed
  exact ⟨_, wire_json_object accepted _, JoseProtoSpec.jwk_refines ((jwk_json_grammar_equivalent same).mpr grammar)⟩

end JoseCodec
