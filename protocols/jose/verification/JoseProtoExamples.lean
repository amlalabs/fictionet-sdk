module

import all JoseBase64
import all JsonProtoSpec.Base64
import JoseProtoFacts

open Aeneas.Std Wire JoseProtoSpec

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

private def rawHeader : Bytes := utf8 "{\"\\u0061lg\":\"Ed25519\",\"typ\":\"aa-agent+jwt\"}"
private def rawClaims : Bytes :=
  utf8 ("{\"iss\":\"issuer\",\"sub\":\"guest\",\"aud\":[\"proxy\"],\"exp\":1800.25," ++
    "\"nbf\":1700,\"iat\":1700,\"jti\":\"once\"}")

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

private def rfcPublicJwk : Object :=
  [(utf8 "x", .text (utf8 "11qYAYKxCrfVS_7TyWQHOg7hcvPapiMlrwIaaPcHURo")),
    (utf8 "alg", .text (utf8 "Ed25519")), (utf8 "kty", .text (utf8 "OKP")),
    (utf8 "crv", .text (utf8 "Ed25519"))]

theorem rfc8037_public_key_with_full_alg :
    JwkGrammar base64url rfcPublicJwk CryptoSpec.ed25519Test1Pub none := by
  unfold JwkGrammar NamesUnique
  decide +kernel

theorem rfc8037_public_key_without_alg :
    Ed25519Okp base64url
      (rfcPublicJwk.filter fun field => field.1 != utf8 "alg") CryptoSpec.ed25519Test1Pub none := by
  refine ⟨by unfold NamesUnique; decide, by decide, by decide, Or.inl (by decide),
    by decide, by decide +kernel, ?_⟩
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
