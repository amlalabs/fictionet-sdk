module

import all JoseBase64
import all JsonProtoSpec.Base64
import JoseProtoFacts
import all JoseWireAgreement
import all JsonProtoSpec.CanonicalWireTrace
import all JsonProtoSpec.Grammar
import all JsonProtoSpec.IndexedFits
import all JsonProtoSpec.Interface
import all JsonProtoSpec.InterfaceLexical
import all JsonProtoSpec.Lexical
import all JsonProtoSpec.Rfc

open Aeneas Aeneas.Std Wire JoseProtoSpec

namespace JoseProtoExamples

private def jwtType : Bytes := utf8 "aa-agent+jwt"

private def parsedHeader : Object :=
  [(utf8 "typ", .text jwtType), (utf8 "alg", .text (utf8 "Ed25519"))]

theorem protected_header_accepts : readHeader jwtType parsedHeader = some jwtType := by decide

theorem rfc_header_accepts_absent_type :
    CompactHeader (· = utf8 "Ed25519") (fun _ => False)
      [(utf8 "alg", .text (utf8 "Ed25519"))] := by
  refine ⟨by unfold NamesUnique; decide, ⟨utf8 "Ed25519", by decide, rfl⟩, ?_⟩
  have missing : lookup (utf8 "crit") [(utf8 "alg", .text (utf8 "Ed25519"))] = none := by decide
  simp [CriticalRecipient, missing]

theorem rfc_last_name_is_lexically_last :
    resolveMembers .last ((utf8 "typ", .text (utf8 "JWT")) :: parsedHeader) =
      some parsedHeader := by decide

theorem rfc_short_and_full_type_agree :
    mediaType jwtType = mediaType (utf8 "application/aa-agent+jwt") := by decide

theorem refuses_none :
    readHeader jwtType [(utf8 "alg", .text (utf8 "none")), (utf8 "typ", .text jwtType)] = none := by
  decide

theorem refuses_polymorphic :
    readHeader jwtType [(utf8 "alg", .text (utf8 "EdDSA")), (utf8 "typ", .text jwtType)] = none := by
  decide

theorem refuses_hmac :
    readHeader jwtType [(utf8 "alg", .text (utf8 "HS256")), (utf8 "typ", .text jwtType)] = none := by
  decide

theorem refuses_wrong_type : readHeader (utf8 "aa-person+jwt") parsedHeader = none := by decide

theorem refuses_duplicate_type :
    readHeader jwtType ((utf8 "typ", .text (utf8 "aa-person+jwt")) :: parsedHeader) = none := by decide

theorem refuses_unknown_critical :
    readHeader jwtType ((utf8 "crit", .texts [utf8 "test"]) :: parsedHeader) = none := by decide

private def values : Object :=
  [(utf8 "iss", .text (utf8 "issuer")), (utf8 "sub", .text (utf8 "guest")),
   (utf8 "aud", .texts [utf8 "proxy"]), (utf8 "exp", .number (7201 / 4 : Rat)),
   (utf8 "nbf", .number 1700), (utf8 "iat", .number 1700), (utf8 "jti", .text (utf8 "once"))]

private def projected : Claims :=
  ⟨some (utf8 "issuer"), some (utf8 "guest"), some [utf8 "proxy"],
   some (7201 / 4 : Rat), some 1700, some 1700, some (utf8 "once")⟩

theorem all_registered_claims : readClaims values = some projected := by decide +kernel

theorem string_audience :
    readClaims [(utf8 "aud", .text (utf8 "proxy"))] =
      some ⟨none, none, some [utf8 "proxy"], none, none, none, none⟩ := by decide

theorem refuses_string_date :
    readClaims [(utf8 "exp", .text (utf8 "1800.25"))] = none := by decide

theorem refuses_duplicate_claim :
    readClaims ((utf8 "exp", .number 1801) :: values) = none := by decide

theorem exp_checked_at_expiration (uri : Bytes → Prop) :
    ¬ ClaimsValid uri (utf8 "proxy") (7201 / 4 : Rat) projected := by
  intro valid
  have h := valid.2.2.2.1 (7201 / 4 : Rat) (by rfl)
  exact (lt_irrefl _ h)

private def headerText := "{\"\\u0061lg\":\"Ed25519\",\"typ\":\"aa-agent+jwt\"}"
private def rawHeader : Bytes := utf8 headerText
private def headerTokens : List JsonProtoSpec.Token :=
  [.leftBrace, .string "alg".toList, .colon, .string "Ed25519".toList, .comma,
    .string "typ".toList, .colon, .string "aa-agent+jwt".toList, .rightBrace]
private def headerMembers : List (List Char × JsonProtoSpec.Value) :=
  [("alg".toList, .string "Ed25519".toList), ("typ".toList, .string "aa-agent+jwt".toList)]

private theorem header_document : JsonProtoSpec.Document headerTokens (.object headerMembers) :=
  ⟨_, .object (.firstMember .string (.moreMembers .string .closeMembers))⟩

set_option maxRecDepth 3000 in
private theorem header_lexed : JsonProtoSpec.generalTokens headerText.toList = some headerTokens := by
  decide +kernel

private def rawClaims : Bytes :=
  utf8 ("{\"iss\":\"issuer\",\"sub\":\"guest\",\"aud\":[\"proxy\"],\"exp\":1800.25," ++
    "\"nbf\":1700,\"iat\":1700,\"jti\":\"once\"}")

set_option maxRecDepth 3000 in
theorem openssl_protected_fields_from_wire :
    JoseCodec.WireJsonObject JoseCodec.headerJsonValue rawHeader parsedHeader.reverse ∧
      HeaderGrammar jwtType parsedHeader.reverse := by
  refine ⟨⟨headerText, headerTokens, headerMembers, by decide +kernel, header_lexed, header_document, rfl⟩, ?_⟩
  · unfold HeaderGrammar NamesUnique
    decide

private def headerSource : Slice U8 := Slice.from rawHeader (by
  have size : rawHeader.length ≤ 64 := by decide +kernel
  scalar_tac)
private def headerExpected : Slice U8 := Slice.from jwtType (by
  have size : jwtType.length ≤ 12 := by decide +kernel
  scalar_tac)
private def headerLimits : fictionet_proto_json.Limits := ⟨64#usize, 1#usize, 2#usize, 12#usize⟩

set_option maxRecDepth 3000 in
private theorem header_bounded : JoseCodec.BoundedWireObject 3#usize headerLimits headerSource headerMembers := by
  let limits := JsonProtoSpec.Runtime.profileLimits headerLimits 3#usize
  have fitsString (chars : List Char) (size : JsonProtoSpec.stringBytes chars ≤ limits.stringBytesMax)
      (ascii : chars.all (fun c => decide (c.toNat < 128)) = true) : JsonProtoSpec.FitsString limits chars := by
    refine ⟨size, fun scalar member => ?_⟩
    have small : scalar.toNat < 128 := of_decide_eq_true (List.all_eq_true.mp ascii scalar member)
    unfold JsonProtoSpec.interoperableScalar JsonProtoSpec.Rfc.InteroperableScalar
    omega
  refine ⟨by decide +kernel, headerText, headerTokens, by decide +kernel, header_lexed, header_document,
    3, by decide +kernel, ?_⟩
  refine .object (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)
    (.cons ?_ (.string ?_) (.cons ?_ (.string ?_) .nil)) <;>
    exact fitsString _ (by decide +kernel) (by decide +kernel)

/-- The translated parser and header checker accept the escaped header
from the signed fixture at exactly three JSON slots and two members. -/
theorem openssl_protected_header_translated :
    ∃ snapshot, fictionet_proto_jose.indexed.object 3#usize headerSource headerLimits =
      Result.ok (.Ok snapshot) ∧
      fictionet_proto_jose.jwt.check_header
        (fictionet_proto_jose.indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject 3#usize)
        snapshot headerSource headerExpected = Result.ok (.Ok ()) := by
  have accepted : HeaderGrammar headerExpected.val (JoseCodec.headerJsonMembers headerMembers) :=
    openssl_protected_fields_from_wire.2
  obtain ⟨_, _, decoded, indexed, grammar⟩ :=
    JoseCodec.typed_header_iff_wire.mpr ⟨_, header_bounded, accepted⟩
  obtain ⟨snapshot, parsed⟩ := JoseCodec.translated_object_of_meaning decoded indexed
  have ascii : JoseAsciiAgreement.IsAscii headerExpected.val := .of_all (by decide +kernel)
  obtain ⟨_, _, decoded', indexed', checked⟩ := JoseCodec.snapshot_json_header parsed ascii
  rw [JoseCodec.decoded_object_members_unique decoded' decoded indexed' indexed] at checked
  exact ⟨snapshot, parsed, checked.mpr grammar⟩

set_option exponentiation.threshold 1200 in
set_option maxRecDepth 3000 in
theorem wire_duplicate_claim_refused :
    ∃ fields, JoseCodec.WireJsonObject JoseCodec.claimJsonValue
        (utf8 "{\"exp\":0,\"\\u0065xp\":1}") fields ∧ readClaims fields = none := by
  let text := "{\"exp\":0,\"\\u0065xp\":1}"
  let tokens : List JsonProtoSpec.Token :=
    [.leftBrace, .string "exp".toList, .colon, .number .zero, .comma,
      .string "exp".toList, .colon, .number (.nonzero false 1 0), .rightBrace]
  let members : List (List Char × JsonProtoSpec.Value) :=
    [("exp".toList, .number .zero), ("exp".toList, .number (.nonzero false 1 0))]
  refine ⟨[(utf8 "exp", .number 0), (utf8 "exp", .number 1)],
    ⟨text, tokens, members, by decide +kernel, by decide +kernel, ?_, ?_⟩, by decide⟩
  · exact ⟨_, .object (.firstMember .number (.moreMembers .number .closeMembers))⟩
  · decide +kernel

private def signedBytes : Bytes :=
  utf8 ("eyJcdTAwNjFsZyI6IkVkMjU1MTkiLCJ0eXAiOiJhYS1hZ2VudCtqd3QifQ." ++
    "eyJpc3MiOiJpc3N1ZXIiLCJzdWIiOiJndWVzdCIsImF1ZCI6WyJwcm94eSJdLCJleHAiOjE4MDAuMjUs" ++
    "Im5iZiI6MTcwMCwiaWF0IjoxNzAwLCJqdGkiOiJvbmNlIn0")

private def signature : Bytes :=
  CryptoSpec.hex ("a16c0b2c5719a79067d82e6782e18e5cac299af63cc1efe75a4e79bab65799e9" ++
    "040d74d50f273b87171786abfb06451302e0d2f65a9ebae56c3b900241a3930d")

theorem openssl_signing_input :
    signingInput base64url rawHeader rawClaims = signedBytes := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem openssl_signature :
    CryptoSpec.ed25519Verify false CryptoSpec.ed25519Test1Pub signedBytes signature = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem openssl_compact_validation :
    ∃ payload, CompactValidation (fun encoded bytes => encoded = base64url bytes)
      (fun bytes members => bytes = rawHeader ∧ members = parsedHeader) .reject
      (· = utf8 "Ed25519") (fun _ => False)
      (fun _ message sig => CryptoSpec.ed25519Verify false CryptoSpec.ed25519Test1Pub message sig = true)
      (compact base64url rawHeader rawClaims signature) payload := by
  let parse (bytes : Bytes) := if bytes = rawHeader then some parsedHeader else none
  apply validJws_refines (parseObject := parse) base64url_no_dot (fun _ => rfl)
  · intro bytes members parsed
    unfold parse at parsed
    split at parsed
    · exact ⟨by assumption, (Option.some.inj parsed).symm⟩
    · cases parsed
  · refine ⟨by decide, rawHeader, rawClaims, signature, parsedHeader, rfl, by decide +kernel,
      by simp [parse], (readHeader_iff .. |>.mp protected_header_accepts).1, ?_⟩
    rw [openssl_signing_input]
    exact openssl_signature

set_option maxRecDepth 32768 in
theorem openssl_direct_signed_jwt_validation :
    DirectSignedJwtValidation (fun encoded bytes => encoded = base64url bytes)
      (fun bytes members => bytes = rawHeader ∧ members = parsedHeader)
      (fun bytes members => bytes = rawClaims ∧ members = values) .reject .reject
      (· = utf8 "Ed25519") (fun _ => False)
      (fun _ message sig => CryptoSpec.ed25519Verify false CryptoSpec.ed25519Test1Pub message sig = true)
      (fun _ => False) (utf8 "proxy") 1700 0 0
      (compact base64url rawHeader rawClaims signature) projected := by
  refine ⟨rawClaims, values, values, ?_, ⟨rfl, rfl⟩, by decide +kernel,
    (readClaims_iff ..).mp all_registered_claims, ?_⟩
  · refine ⟨base64url rawHeader, base64url rawClaims, base64url signature, rawHeader, signature,
      parsedHeader, parsedHeader, base64url_no_dot _, base64url_no_dot _, base64url_no_dot _,
      rfl, rfl, ⟨rfl, rfl⟩, by decide, ?_, rfl, rfl, ?_⟩
    · exact header_refines ((readHeader_iff ..).mp protected_header_accepts).1
    · have absent : lookup (utf8 "cty") parsedHeader = none := by decide
      refine ⟨by simp [DirectJwtContent, absent], ?_⟩
      change CryptoSpec.ed25519Verify false CryptoSpec.ed25519Test1Pub
        (signingInput base64url rawHeader rawClaims) signature = true
      rw [openssl_signing_input]
      exact openssl_signature
  · apply claims_valid_zero_leeway
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro issuer found
      have same : utf8 "issuer" = issuer := Option.some.inj found
      subst issuer
      unfold StringOrURI
      have noColon : (58#u8 : Wire.Byte) ∉ utf8 "issuer" := by decide
      exact fun colon => noColon colon
    · intro subject found
      have same : utf8 "guest" = subject := Option.some.inj found
      subst subject
      unfold StringOrURI
      have noColon : (58#u8 : Wire.Byte) ∉ utf8 "guest" := by decide
      exact fun colon => noColon colon
    · intro audience found
      have same : [utf8 "proxy"] = audience := Option.some.inj found
      subst audience
      refine ⟨by simp, ?_⟩
      intro recipient present
      have same : recipient = utf8 "proxy" := List.mem_singleton.mp present
      subst recipient
      unfold StringOrURI
      have noColon : (58#u8 : Wire.Byte) ∉ utf8 "proxy" := by decide
      exact fun colon => noColon colon
    · intro expiration found
      have same : (7201 / 4 : Rat) = expiration := Option.some.inj found
      subst expiration
      decide +kernel
    · intro notBefore found
      have same : (1700 : Rat) = notBefore := Option.some.inj found
      subst notBefore
      decide +kernel

theorem rfc_nested_type_dispatches_before_claims :
    ¬ DirectJwtContent ((utf8 "cty", .text (utf8 "Application/JwT")) :: parsedHeader) := by
  have contentType : lookup (utf8 "cty")
      ((utf8 "cty", .text (utf8 "Application/JwT")) :: parsedHeader) =
      some (.text (utf8 "Application/JwT")) := by decide
  have nested : jwtMediaType (utf8 "Application/JwT") := by
    unfold jwtMediaType
    decide
  simp [DirectJwtContent, contentType, nested]

private def rfcPublicJwk : Object :=
  [(utf8 "x", .text (utf8 "11qYAYKxCrfVS_7TyWQHOg7hcvPapiMlrwIaaPcHURo")),
    (utf8 "alg", .text (utf8 "Ed25519")), (utf8 "kty", .text (utf8 "OKP")),
    (utf8 "crv", .text (utf8 "Ed25519"))]

theorem rfc8037_public_key_with_full_alg :
    JwkGrammar base64url rfcPublicJwk CryptoSpec.ed25519Test1Pub none := by
  unfold JwkGrammar NamesUnique SingleKeyUse
  decide +kernel

theorem rfc8037_public_key_without_alg :
    Ed25519Okp base64url
      (rfcPublicJwk.filter fun field => field.1 != utf8 "alg") CryptoSpec.ed25519Test1Pub none := by
  refine ⟨by unfold NamesUnique; decide, by decide, by decide, Or.inl (by decide),
    by decide, by decide +kernel, single_key_use_consistent (Or.inl (by decide)), ?_⟩
  decide

theorem rfc8037_canonical_thumbprint_input :
    thumbprintInput base64url CryptoSpec.ed25519Test1Pub =
      utf8 "{\"crv\":\"Ed25519\",\"kty\":\"OKP\",\"x\":\"11qYAYKxCrfVS_7TyWQHOg7hcvPapiMlrwIaaPcHURo\"}" := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem rfc8037_sha256_thumbprint :
    thumbprint base64url CryptoSpec.ed25519Test1Pub =
      utf8 "kPrK_qmxVWaYVA9wwBF6Iuo3vVzz7TxHCTwXBygrS4k" := by
  decide +kernel

end JoseProtoExamples
