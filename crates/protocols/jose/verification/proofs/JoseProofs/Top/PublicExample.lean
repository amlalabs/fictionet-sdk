module

public import JoseProofs.Top.PublicRfc
public import JoseProofs.Top.VerifyExample
public import JsonProofs.Top.JsonRfc
import all Jose.Witnesses.Fixtures
import all Jose.Spec.Rfc
import all Jose.Facts.Base64
import all JsonProtoSpec.Base64
import all Jose.Facts.ProtoSpec
import all JsonProtoSpec.Rfc
import all JsonProtoSpec.Lexical
import all JsonProtoSpec.Grammar

/-!
# Inputs the public JOSE functions accept

Runs of the shipped `verify_jws`, `verify_jwt`, `decode_jwk` and
`decode_public_jwk` on the RFC 8037 A.1 key, for the RFC acceptance test.
The JSON texts are decoded by the shipped decoder through `crates/protocols/json`'s
completeness theorem (`JsonRfc.decode_complete`), which needs each text to
be I-JSON within the decoder's limits. Only `ProtoJoseAcceptance.lean` imports this
module: the kernel computes the checks.
-/

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose JoseIndexedParser JsonProtoSpec

namespace JosePublicExample

/-- Room for 128 JSON values. -/
def values : Usize := 128#usize

/-- JSON limits the examples fit. -/
def limitsJ : fictionet_proto_json.Limits :=
  fictionet_proto_json.Limits.mk 128#usize 4#usize 128#usize 128#usize

/-- The scalars of a string as RFC 8259 string atoms. -/
def atoms (s : String) : List StringAtom := s.toList.map .scalar

theorem list_bytes (l : Bytes) :
    JoseProtoSpec.toByteArray l = (l.map (fun b => UInt8.ofNat b.val)).toByteArray := by
  apply ByteArray.ext
  simp [JoseProtoSpec.toByteArray]

/-- What the decoder's limits ask of a JSON text. -/
abbrev Within (bytes : Slice U8) (value : RfcValue) : Prop :=
  Rfc.WithinLimits
    { size := some limitsJ.input_bytes_max.val
      depth := some limitsJ.depth_max.val
      number := fun number => match number with
        | .zero => True
        | .nonzero _ coefficient scale =>
            10 ^ (-scale).toNat ≤ coefficient * 10 ^ scale.toNat * 2 ^ 1074 ∧
            coefficient * 10 ^ scale.toNat ≤ 10 ^ (-scale).toNat * ((2 ^ 53 - 1) * 2 ^ 971)
      string := fun atoms => ∃ scalars, Rfc.decodeAtoms atoms = some scalars ∧
        (∀ scalar ∈ scalars, Rfc.InteroperableScalar scalar) ∧
        (String.ofList scalars).utf8ByteSize ≤ limitsJ.string_bytes_max.val }
    (bytes.val.map (fun byte => UInt8.ofNat byte.val)).toByteArray value

/-- The shipped parser returns an object for an I-JSON object text within
its limits. -/
theorem object_parses (bytes : Slice U8) (fields : List (List StringAtom × RfcValue))
    (text : Rfc.IJsonText (JoseProtoSpec.toByteArray bytes.val) (.object fields))
    (within : Within bytes (.object fields)) (short : bytes.val.length ≤ 128) :
    ∃ doc, (parser values).object bytes limitsJ = ok (.Ok doc) := by
  have text' := text
  rw [list_bytes] at text'
  obtain ⟨document, decoded, _⟩ := JsonRfc.decode_complete values bytes limitsJ (.object fields) text'
    within short short
  obtain ⟨root, rootRun, rootKind⟩ := root_object decoded (by rw [← wire_bytes]; exact text.1)
  obtain ⟨doc, hdoc⟩ := JoseIndexedObject.object_complete bytes limitsJ document decoded
    (JsonProtoSpec.Runtime.document_node_bound
      ((JsonProtoSpec.Runtime.decode_eq_decode_with values bytes limitsJ).symm.trans decoded)).2
    root rootRun rootKind
  exact ⟨doc, (JoseIndexedObject.indexed_parser_object_eq values bytes limitsJ).trans hdoc⟩

/-- The protected header's members, as RFC 8259 reads them. -/
theorem header_ijson :
    Rfc.IJsonText (JoseProtoSpec.toByteArray JoseVerifyExample.header)
      (.object JoseVerifyExample.headerFields) := by
  have htext : Rfc.JsonText (JoseProtoSpec.toByteArray JoseVerifyExample.header)
      (.object JoseVerifyExample.headerFields) := by
    exists "{\"alg\":\"Ed25519\",\"typ\":\"JWT\"}", JoseVerifyExample.headerTokens
    exact ⟨by decide +kernel, by decide +kernel,
      ⟨_, .object (.firstMember .string (.moreMembers .string .closeMembers))⟩⟩
  refine ⟨htext, ?_⟩
  have members : Rfc.IJsonMembers JoseVerifyExample.headerFields ["alg".toList, "typ".toList] :=
    .cons ⟨by decide, by unfold Rfc.InteroperableScalar; decide⟩
      (.elementString (scalars := "Ed25519".toList) ⟨by decide, by unfold Rfc.InteroperableScalar; decide⟩)
      (.cons ⟨by decide, by unfold Rfc.InteroperableScalar; decide⟩
        (.elementString (scalars := "JWT".toList) ⟨by decide, by unfold Rfc.InteroperableScalar; decide⟩)
        .nil)
  exact .object members (by decide)

/-- A string within the decoder's limits. -/
theorem string_within (s : String) (atoms' : List StringAtom) (decoded : Rfc.decodeAtoms atoms' = some s.toList)
    (interoperable : ∀ c ∈ s.toList, Rfc.InteroperableScalar c) (small : s.utf8ByteSize ≤ 128) :
    ∃ scalars, Rfc.decodeAtoms atoms' = some scalars ∧
      (∀ scalar ∈ scalars, Rfc.InteroperableScalar scalar) ∧
      (String.ofList scalars).utf8ByteSize ≤ limitsJ.string_bytes_max.val :=
  ⟨s.toList, decoded, interoperable, by simpa [limitsJ] using small⟩

/-- The header is within the decoder's limits. -/
theorem header_within (bytes : Slice U8) (hb : bytes.val = JoseVerifyExample.header) :
    Within bytes (.object JoseVerifyExample.headerFields) := by
  refine ⟨fun n h => ?_, fun n h => ?_, .object (fun m hm => ?_) (fun m hm => ?_)⟩
  · simp only [limitsJ, Option.some.injEq] at h
    subst h
    rw [hb]
    simp only [List.size_toByteArray, List.length_map]
    decide
  · simp only [limitsJ, Option.some.injEq] at h
    subst h
    decide
  · simp only [JoseVerifyExample.headerFields, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact string_within "alg" _ (by decide) (by unfold Rfc.InteroperableScalar; decide) (by decide)
    · exact string_within "typ" _ (by decide) (by unfold Rfc.InteroperableScalar; decide) (by decide)
  · simp only [JoseVerifyExample.headerFields, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact .string (string_within "Ed25519" _ (by decide) (by unfold Rfc.InteroperableScalar; decide)
        (by decide))
    · exact .string (string_within "JWT" _ (by decide) (by unfold Rfc.InteroperableScalar; decide)
        (by decide))

/-- The empty claims set, as RFC 8259 reads it. -/
theorem claims_ijson : Rfc.IJsonText (JoseProtoSpec.toByteArray JoseVerifyExample.claims) (.object []) := by
  have htext : Rfc.JsonText (JoseProtoSpec.toByteArray JoseVerifyExample.claims) (.object []) := by
    exists "{}", [.leftBrace, .rightBrace]
    exact ⟨by decide +kernel, by decide +kernel, ⟨_, .object .emptyMembers⟩⟩
  exact ⟨htext, .object .nil (by decide)⟩

theorem claims_within (bytes : Slice U8) (hb : bytes.val = JoseVerifyExample.claims) :
    Within bytes (.object []) := by
  refine ⟨fun n h => ?_, fun n h => ?_, .object (fun m hm => by simp at hm) (fun m hm => by simp at hm)⟩
  · simp only [limitsJ, Option.some.injEq] at h
    subst h
    rw [hb]
    simp only [List.size_toByteArray, List.length_map]
    decide
  · simp only [limitsJ, Option.some.injEq] at h
    subst h
    decide

/-- The RFC 8032 §5.1.7 verifier with the cofactored equation. -/
def exVerifier : jwt.VerifyEd25519 Unit where
  verify key message signature :=
    ok (if CryptoSpec.ed25519Verify true key.val message.val signature.val then .Valid
      else .Invalid)

theorem ex_verifies (key : Array U8 32#usize) (message : Slice U8) (signature : Array U8 64#usize) :
    exVerifier.verify key message signature =
      ok (if CryptoSpec.ed25519Verify JoseProtoSpec.Equation.cofactored.usesCofactor key.val
        message.val signature.val then .Valid else .Invalid) := rfl

/-- The RFC 8037 A.1 public key. -/
def exKey : Array U8 32#usize :=
  Array.make 32#usize JoseProtoSpec.Satisfiable.publicKey JoseVerifyExample.public_key_length

/-- The expected type, `JWT`. -/
def exTyp : Slice U8 := Slice.from (JoseProtoSpec.utf8 "JWT") (by
  have : 4294967295 ≤ Usize.max := by scalar_tac
  have len : (JoseProtoSpec.utf8 "JWT").length = 3 := by decide
  omega)

/-- A 100-octet buffer. -/
def buffer : Slice U8 := Slice.from (List.replicate 100 0#u8) (by
  have : 4294967295 ≤ Usize.max := by scalar_tac
  simp; omega)

/-- Buffers and JSON limits for the examples. -/
def exWorkspace : jwt.Workspace := jwt.Workspace.mk buffer buffer buffer limitsJ

/-- The example JWS. -/
def jwsWire : Bytes := JoseProtoSpec.compact JoseProtoSpec.base64url JoseVerifyExample.header
  JoseProtoSpec.Satisfiable.payload JoseVerifyExample.signature

theorem jwsWire_length : jwsWire.length = 162 := by
  simp [jwsWire, JoseProtoSpec.compact, JoseProtoSpec.signingInput, JoseProtoSpec.base64url_length,
    JoseVerifyExample.signature_length]
  decide

def jwsSlice : Slice U8 := Slice.from jwsWire (by
  have : 4294967295 ≤ Usize.max := by scalar_tac
  rw [jwsWire_length]; omega)

/-- The shipped parser reads the example header and `check_header` accepts it. -/
theorem header_accepted (bytes : Slice U8) (hb : bytes.val = JoseVerifyExample.header) :
    ∃ doc, (parser values).object bytes exWorkspace.json_limits = ok (.Ok doc) ∧
      jwt.check_header (parser values).JsonObjectInst doc bytes exTyp = ok (.Ok ()) := by
  obtain ⟨doc, run⟩ := object_parses bytes JoseVerifyExample.headerFields (by rw [hb]; exact header_ijson)
    (header_within bytes hb) (by rw [hb]; decide)
  refine ⟨doc, run, ?_⟩
  obtain ⟨hp⟩ := JoseVerifyEffect.headerParsed_of (JosePublicRfc.header_parses bytes limitsJ doc run)
  have object := hp.object
  rw [hb] at object
  have same := JoseIndexedMeaning.jose_object_unique object JoseVerifyExample.header_object
  have unique := hp.unique
  have member := hp.member
  rw [same] at unique member
  have alg : JoseProtoSpec.lookup (JoseProtoSpec.utf8 "alg") JoseVerifyExample.members =
      some (.text (JoseProtoSpec.utf8 "Ed25519")) := by decide
  have crit : JoseProtoSpec.lookup (JoseProtoSpec.utf8 "crit") JoseVerifyExample.members = none := by
    decide
  have noCty : JoseProtoSpec.lookup (JoseProtoSpec.utf8 "cty") JoseVerifyExample.members = none := by
    decide
  refine (JoseFieldsRfc.check_header_rfc (parser values).JsonObjectInst doc bytes exTyp
    JoseVerifyExample.members hp.value unique member hp.string).mpr ?_
  refine ⟨⟨unique, ⟨_, alg, rfl⟩, by simp [JoseProtoSpec.CriticalRecipient, crit]⟩, fun critical => ?_,
    Or.inl (by decide), ?_⟩
  · cases critical <;> simp [JoseProtoSpec.CriticalChoice.Holds, JoseProtoSpec.CriticalProducer, crit]
  · refine ⟨by decide, by decide, crit, ?_⟩
    exact ⟨by decide, by simp [JoseProtoSpec.DirectJwtContent, noCty], noCty⟩

/-- The shipped `verify_jws` accepts the example JWS. -/
theorem jws_accepted : ∃ n final back,
    jwt.verify_jws values exVerifier jwsSlice exTyp exKey exWorkspace = ok (.Ok n, final, back) := by
  obtain ⟨n, final, back1, run⟩ := JoseVerifyRfc.verify_compact_accepts JoseBase64Instance.codec
    (parser values) exVerifier .cofactored JoseBase64Instance.decodes ex_verifies
    JoseVerifyExample.header JoseProtoSpec.Satisfiable.payload JoseVerifyExample.signature jwsSlice
    exTyp exKey exWorkspace (by simp [jwsSlice, jwsWire]) JoseVerifyExample.signature_length
    (by
      have : JoseVerifyExample.header.length = 29 := by decide
      simp [exWorkspace, buffer]; omega)
    (by
      have : JoseProtoSpec.Satisfiable.payload.length = 26 := by decide
      simp [exWorkspace, buffer]; omega)
    header_accepted JoseVerifyExample.signature_valid
  obtain ⟨back, hrun⟩ := JoseCodec.verify_jws_of_compact values exVerifier jwsSlice exTyp exKey
    exWorkspace (.Ok n) final back1 run
  exact ⟨n, final, back, hrun⟩

/-- The claims record with no claim present. -/
def noClaims : jwt.RegisteredClaims :=
  jwt.RegisteredClaims.mk none none none none none none none

/-- An empty slice. -/
def emptySlice : Slice U8 := Slice.from [] (by simp)

/-- A recipient at time 1. -/
def exRecipient : jwt.Recipient := jwt.Recipient.mk emptySlice 1#u64

/-- The example JWT. -/
def jwtWire : Bytes := JoseProtoSpec.compact JoseProtoSpec.base64url JoseVerifyExample.header
  JoseVerifyExample.claims JoseVerifyExample.jwtSignature

theorem jwtWire_length : jwtWire.length = 130 := by
  simp [jwtWire, JoseProtoSpec.compact, JoseProtoSpec.signingInput, JoseProtoSpec.base64url_length,
    JoseVerifyExample.jwt_signature_length]
  decide

def jwtSlice : Slice U8 := Slice.from jwtWire (by
  have : 4294967295 ≤ Usize.max := by scalar_tac
  rw [jwtWire_length]; omega)

/-- The shipped parser reads the empty claims set, and `validate_claims`
accepts it. -/
theorem claims_accepted (payload : Slice U8) (hp : payload.val = JoseVerifyExample.claims)
    (text : Slice U8) :
    ∃ doc, (parser values).object payload limitsJ = ok (.Ok doc) ∧
      jwt.validate_claims (parser values).JsonObjectInst doc payload exRecipient text =
        ok (.Ok noClaims, text) := by
  obtain ⟨doc, run⟩ := object_parses payload [] (by rw [hp]; exact claims_ijson)
    (claims_within payload hp) (by rw [hp]; decide)
  refine ⟨doc, run, ?_⟩
  obtain ⟨ip⟩ := indexed_parses payload limitsJ doc run
  have object := ip.object
  rw [hp] at object
  have same := JoseIndexedMeaning.jose_object_unique object JoseVerifyExample.claims_object
  have absent : ∀ f, ip.handle f = none := by
    intro f
    have hf := ip.found f
    rw [same] at hf
    simp only [JoseProtoSpec.lookup, List.find?_nil, Option.map_none, Option.map_eq_none_iff] at hf
    exact hf
  have memberNone : ∀ fieldName : Slice U8,
      (parser values).JsonObjectInst.member doc payload fieldName = ok none := by
    intro fieldName
    rw [ip.member, absent]
  have parsed : jwt.parse_claims (parser values).JsonObjectInst doc payload = ok (.Ok noClaims) :=
    JoseFieldsEffect.parse_claims_none (parser values).JsonObjectInst doc payload memberNone
  exact JoseClaimsRfc.validate_claims_empty _ doc payload memberNone parsed exRecipient text

/-- The shipped `verify_jwt` accepts the example JWT. -/
theorem jwt_accepted : ∃ verified final back,
    jwt.verify_jwt values exVerifier jwtSlice exTyp exKey exRecipient exWorkspace =
      ok (.Ok verified, final, back) := by
  have onWire : jwtSlice.val = jwtWire := by simp [jwtSlice]
  obtain ⟨n, final, back, run⟩ := JoseVerifyRfc.verify_compact_accepts JoseBase64Instance.codec
    (parser values) exVerifier .cofactored JoseBase64Instance.decodes ex_verifies
    JoseVerifyExample.header JoseVerifyExample.claims JoseVerifyExample.jwtSignature jwtSlice
    exTyp exKey exWorkspace onWire JoseVerifyExample.jwt_signature_length
    (by
      have : JoseVerifyExample.header.length = 29 := by decide
      simp [exWorkspace, buffer]; omega)
    (by
      have : JoseVerifyExample.claims.length = 2 := by decide
      simp [exWorkspace, buffer]; omega)
    header_accepted JoseVerifyExample.jwt_signature_valid
  obtain ⟨vf⟩ :=
    JoseVerifyRfc.verify_compact_facts JoseBase64Instance.codec (parser values) exVerifier .cofactored
      JoseBase64Instance.decodes JoseBase64Instance.progress JoseBase64Instance.decodes_only
      JosePublicRfc.header_parses ex_verifies jwtSlice exTyp exKey exWorkspace n final back run
  have sameP : vf.p = JoseVerifyExample.claims := by
    have spelled := vf.onWire
    rw [onWire, jwtWire] at spelled
    unfold JoseProtoSpec.compact JoseProtoSpec.signingInput at spelled
    obtain ⟨_, encodedP, _⟩ := JoseProtoSpec.Satisfiable.compact_split_unique
      (JoseProtoSpec.base64url_no_dot _) (JoseProtoSpec.base64url_no_dot _)
      (JoseProtoSpec.base64url_no_dot _) (JoseProtoSpec.base64url_no_dot _) spelled
    have left := JoseProtoSpec.Satisfiable.decode64_base64url JoseVerifyExample.claims
    rw [encodedP] at left
    exact (JoseProtoSpec.Satisfiable.decode64_functional
      (JoseProtoSpec.Satisfiable.decode64_base64url vf.p) left)
  have payloadMeaning : final.payload.val.take n.val = JoseVerifyExample.claims := by
    rw [vf.payloadMeaning, sameP]
  have nLen : n.val = JoseVerifyExample.claims.length := by
    rw [vf.payloadLen, sameP]
  have fits : n.val ≤ final.payload.val.length := by
    by_contra long
    rw [List.take_of_length_le (by omega)] at payloadMeaning
    have := congrArg List.length payloadMeaning
    omega
  obtain ⟨payload, payloadRun, payloadVal, _⟩ := JoseCodec.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨n⟩ final.payload fits)
  have payloadIs : payload.val = JoseVerifyExample.claims := by
    rw [payloadVal]
    simp [List.slice, payloadMeaning]
  obtain ⟨doc, parsed, valid⟩ := claims_accepted payload payloadIs final.text
  replace parsed : (parser values).object payload final.json_limits = ok (.Ok doc) := by
    rw [vf.limits]
    exact parsed
  obtain ⟨final', back1, hcompactJwt⟩ := JoseJwtRfc.verify_compact_jwt_of_parts
    JoseBase64Instance.codec (parser values) exVerifier jwtSlice exTyp exKey exRecipient exWorkspace
    n final back payload doc noClaims final.text run payloadRun parsed valid
  obtain ⟨back', hjwt⟩ := JosePublicEffect.verify_jwt_of_compact_jwt values exVerifier jwtSlice
    exTyp exKey exRecipient exWorkspace (jwt.VerifiedJwt.mk n noClaims) final' back1 hcompactJwt
  exact ⟨jwt.VerifiedJwt.mk n noClaims, final', back', hjwt⟩

section JwkReaders

variable {J : Type} (jsonImpl : json.JsonObject J) (doc : J) (source : Slice U8)
  (members : JoseProtoSpec.Object) (value : Usize → JoseProtoSpec.Value)
  (handle : Bytes → Option Usize)

private theorem handle_some {f : Bytes} {v : JoseProtoSpec.Value}
    (found : (handle f).map value = some v) : ∃ i, handle f = some i ∧ value i = v := by
  cases h : handle f with
  | none => rw [h] at found; cases found
  | some i => rw [h] at found; exact ⟨i, rfl, Option.some.inj found⟩

private theorem handle_none {f : Bytes} (found : (handle f).map value = none) : handle f = none := by
  simpa using found

/-- `key_members` and `public_key_members` accept an Ed25519 public JWK. -/
theorem jwk_readers_accept
    (member : ∀ fieldName : Slice U8, jsonImpl.member doc source fieldName = ok (handle fieldName.val))
    (found : ∀ fieldName : Bytes, (handle fieldName).map value = JoseProtoSpec.lookup fieldName members)
    (string : ∀ (i : Usize) (query : Slice U8),
      jsonImpl.string_eq doc source i query = ok (decide (value i = .text query.val)))
    (copies : ∀ (i : Usize) (output final : Slice U8) (n : Usize),
      jsonImpl.copy_text doc source i output = ok (.Ok n, final) →
      final.length = output.length ∧ n.val ≤ output.length ∧ value i = .text (final.val.take n.val))
    (copyOk : ∀ (i : Usize) (t : Bytes) (output : Slice U8), value i = .text t →
      t.length ≤ output.val.length → ∃ n final, jsonImpl.copy_text doc source i output = ok (.Ok n, final))
    (pk : Bytes) (pkLen : pk.length = 32)
    (noUse : JoseProtoSpec.lookup (JoseProtoSpec.utf8 "use") members = none)
    (alg : JoseProtoSpec.lookup (JoseProtoSpec.utf8 "alg") members = some (.text (JoseProtoSpec.utf8 "Ed25519")))
    (kty : JoseProtoSpec.lookup (JoseProtoSpec.utf8 "kty") members = some (.text (JoseProtoSpec.utf8 "OKP")))
    (crv : JoseProtoSpec.lookup (JoseProtoSpec.utf8 "crv") members = some (.text (JoseProtoSpec.utf8 "Ed25519")))
    (x : JoseProtoSpec.lookup (JoseProtoSpec.utf8 "x") members = some (.text (JoseProtoSpec.base64url pk)))
    (noD : JoseProtoSpec.lookup (JoseProtoSpec.utf8 "d") members = none) :
    (∃ key, jwk.key_members JoseBase64Instance.codec jsonImpl doc source = ok (.Ok key)) ∧
      ∃ key, jwk.public_key_members JoseBase64Instance.codec jsonImpl doc source = ok (.Ok key) := by
  have hUse := handle_none value handle (by rw [found]; exact noUse)
  have hD := handle_none value handle (by rw [found]; exact noD)
  obtain ⟨ia, hA, vA⟩ := handle_some value handle (by rw [found]; exact alg)
  obtain ⟨ik, hK, vK⟩ := handle_some value handle (by rw [found]; exact kty)
  obtain ⟨ic, hC, vC⟩ := handle_some value handle (by rw [found]; exact crv)
  obtain ⟨ix, hX, vX⟩ := handle_some value handle (by rw [found]; exact x)
  obtain ⟨k, keyRun, _⟩ := JoseJwkRfc.decode_key_accepts JoseBase64Instance.codec jsonImpl doc
    source value JoseBase64Instance.decodes copies copyOk ix pk pkLen vX
  obtain ⟨hKey, hPub⟩ := JoseJwkRfc.jwk_readers_accept_effect JoseBase64Instance.codec jsonImpl doc
    source value handle member string ia ik ic ix k hUse hD hA vA hK vK hC vC hX keyRun
  exact ⟨⟨jwk.Jwk.mk (jwk.PublicJwk.mk k) none, hKey⟩, ⟨jwk.PublicJwk.mk k, hPub⟩⟩

end JwkReaders

/-- The RFC 8037 A.1 public key's `x`. -/
def xString : String := "11qYAYKxCrfVS_7TyWQHOg7hcvPapiMlrwIaaPcHURo"

/-- The RFC 8037 A.1 public JWK, with the fully specified `alg` RFC 9864
§2.2 defines. -/
def jwkString : String :=
  "{\"kty\":\"OKP\",\"crv\":\"Ed25519\",\"alg\":\"Ed25519\",\"x\":\"11qYAYKxCrfVS_7TyWQHOg7hcvPapiMlrwIaaPcHURo\"}"

def jwkText : Bytes := JoseProtoSpec.utf8 jwkString

/-- The members RFC 8259 reads from the JWK. -/
def jwkFields : List (List StringAtom × RfcValue) :=
  [(atoms "kty", .string (atoms "OKP")), (atoms "crv", .string (atoms "Ed25519")),
    (atoms "alg", .string (atoms "Ed25519")), (atoms "x", .string (atoms xString))]

/-- The tokens RFC 8259 §§2–7 read from the JWK. -/
def jwkTokens : List RfcToken :=
  [.leftBrace, .string (atoms "kty"), .colon, .string (atoms "OKP"), .comma,
    .string (atoms "crv"), .colon, .string (atoms "Ed25519"), .comma,
    .string (atoms "alg"), .colon, .string (atoms "Ed25519"), .comma,
    .string (atoms "x"), .colon, .string (atoms xString), .rightBrace]

/-- The JWK's members after escape processing. -/
def jwkMembers : JoseProtoSpec.Object :=
  [(JoseProtoSpec.utf8 "kty", .text (JoseProtoSpec.utf8 "OKP")),
    (JoseProtoSpec.utf8 "crv", .text (JoseProtoSpec.utf8 "Ed25519")),
    (JoseProtoSpec.utf8 "alg", .text (JoseProtoSpec.utf8 "Ed25519")),
    (JoseProtoSpec.utf8 "x", .text (JoseProtoSpec.utf8 xString))]

theorem jwk_text : Rfc.JsonText (JoseProtoSpec.toByteArray jwkText) (.object jwkFields) := by
  exists jwkString, jwkTokens
  exact ⟨by decide +kernel, by decide +kernel,
    ⟨_, .object (.firstMember .string (.moreMembers .string (.moreMembers .string
      (.moreMembers .string .closeMembers))))⟩⟩

/-- RFC 7517 §4: the JWK is a UTF-8 JSON object with these members. -/
theorem jwk_object : JoseProtoSpec.JoseObject jwkText jwkMembers :=
  ⟨jwkFields, jwk_text, by decide +kernel⟩

theorem jwk_ijson : Rfc.IJsonText (JoseProtoSpec.toByteArray jwkText) (.object jwkFields) := by
  refine ⟨jwk_text, ?_⟩
  have members : Rfc.IJsonMembers jwkFields ["kty".toList, "crv".toList, "alg".toList, "x".toList] :=
    .cons ⟨by decide, by unfold Rfc.InteroperableScalar; decide⟩
      (.elementString (scalars := "OKP".toList) ⟨by decide, by unfold Rfc.InteroperableScalar; decide⟩)
      (.cons ⟨by decide, by unfold Rfc.InteroperableScalar; decide⟩
        (.elementString (scalars := "Ed25519".toList) ⟨by decide, by unfold Rfc.InteroperableScalar; decide⟩)
        (.cons ⟨by decide, by unfold Rfc.InteroperableScalar; decide⟩
          (.elementString (scalars := "Ed25519".toList)
            ⟨by decide, by unfold Rfc.InteroperableScalar; decide⟩)
          (.cons ⟨by decide, by unfold Rfc.InteroperableScalar; decide⟩
            (.elementString (scalars := xString.toList)
              ⟨by decide +kernel, by unfold Rfc.InteroperableScalar; decide +kernel⟩)
            .nil)))
  exact .object members (by decide)

theorem jwk_length : jwkText.length = 95 := by decide +kernel

theorem jwk_within (bytes : Slice U8) (hb : bytes.val = jwkText) : Within bytes (.object jwkFields) := by
  refine ⟨fun n h => ?_, fun n h => ?_, .object (fun m hm => ?_) (fun m hm => ?_)⟩
  · simp only [limitsJ, Option.some.injEq] at h
    subst h
    rw [hb]
    simp only [List.size_toByteArray, List.length_map, jwk_length]
    decide
  · simp only [limitsJ, Option.some.injEq] at h
    subst h
    decide +kernel
  · simp only [jwkFields, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact string_within "kty" _ (by decide) (by unfold Rfc.InteroperableScalar; decide) (by decide)
    · exact string_within "crv" _ (by decide) (by unfold Rfc.InteroperableScalar; decide) (by decide)
    · exact string_within "alg" _ (by decide) (by unfold Rfc.InteroperableScalar; decide) (by decide)
    · exact string_within "x" _ (by decide) (by unfold Rfc.InteroperableScalar; decide) (by decide)
  · simp only [jwkFields, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact .string (string_within "OKP" _ (by decide) (by unfold Rfc.InteroperableScalar; decide)
        (by decide))
    · exact .string (string_within "Ed25519" _ (by decide) (by unfold Rfc.InteroperableScalar; decide)
        (by decide))
    · exact .string (string_within "Ed25519" _ (by decide) (by unfold Rfc.InteroperableScalar; decide)
        (by decide))
    · exact .string (string_within xString _ (by decide +kernel)
        (by unfold Rfc.InteroperableScalar; decide +kernel) (by decide +kernel))

/-- `x` is the RFC 7515 §2 base64url of the RFC 8037 A.1 public key. -/
theorem x_spelled : JoseProtoSpec.utf8 xString = JoseProtoSpec.base64url JoseProtoSpec.Satisfiable.publicKey := by
  decide +kernel

def jwkSlice : Slice U8 := Slice.from jwkText (by
  have : 4294967295 ≤ Usize.max := by scalar_tac
  rw [jwk_length]; omega)

/-- The shipped `decode_jwk` and `decode_public_jwk` accept the example JWK. -/
theorem jwk_accepted : (∃ key, jwk.decode_jwk values jwkSlice limitsJ = ok (.Ok key)) ∧
    ∃ key, jwk.decode_public_jwk values jwkSlice limitsJ = ok (.Ok key) := by
  have hb : jwkSlice.val = jwkText := by simp [jwkSlice]
  obtain ⟨doc, run⟩ := object_parses jwkSlice jwkFields (by rw [hb]; exact jwk_ijson)
    (jwk_within jwkSlice hb) (by rw [hb, jwk_length]; decide)
  obtain ⟨ij⟩ := indexed_jwk jwkSlice limitsJ doc run
  have object := ij.object
  rw [hb] at object
  have same := JoseIndexedMeaning.jose_object_unique object jwk_object
  have found' : ∀ fieldName : Bytes, (ij.handle fieldName).map ij.value =
      JoseProtoSpec.lookup fieldName jwkMembers := by
    intro f; rw [← same]; exact ij.found f
  obtain ⟨⟨k1, run1⟩, ⟨k2, run2⟩⟩ := jwk_readers_accept (parser values).JsonObjectInst doc jwkSlice
    jwkMembers ij.value ij.handle ij.member found' ij.stringEq ij.copyText ij.copyComplete
    JoseProtoSpec.Satisfiable.publicKey JoseVerifyExample.public_key_length (by decide) (by decide)
    (by decide) (by decide) (by rw [← x_spelled]; decide) (by decide)
  have run' : indexed.object values jwkSlice limitsJ = ok (.Ok doc) :=
    (JoseIndexedObject.indexed_parser_object_eq values jwkSlice limitsJ).symm.trans run
  constructor
  · exact ⟨k1, JosePublicEffect.decode_jwk_of_parts values jwkSlice limitsJ doc k1 run' run1⟩
  · exact ⟨k2, JosePublicEffect.decode_public_jwk_of_parts values jwkSlice limitsJ doc k2 run' run2⟩

/-- No JSON object is spelled by no octets. -/
theorem no_empty_object (members : JoseProtoSpec.Object) : ¬ JoseProtoSpec.JoseObject [] members := by
  rintro ⟨fields, htext, _⟩
  obtain ⟨tp⟩ := JoseIndexedMeaning.jsonTextParts_of htext
  have known : String.fromUTF8? (JoseProtoSpec.toByteArray []) = some "" := by decide
  have same := Option.some.inj (tp.utf8.symm.trans known)
  have lexed := tp.lexed
  rw [same] at lexed
  have empty : rfcTokens "".toList = some [] := by decide
  have htok : tp.tokens = [] := Option.some.inj (lexed.symm.trans empty)
  obtain ⟨_, hr⟩ := htok ▸ tp.reads
  cases hr

end JosePublicExample
