module

public import Jose.Witnesses.Fixtures
import all Jose.Witnesses.Fixtures
import all Jose.Spec.Rfc
import all Jose.Facts.Base64
import all Jose.Facts.Base64
import all JsonProtoSpec.Base64
import all Jose.Facts.ProtoSpec
import all JsonProtoSpec.Rfc
import all JsonProtoSpec.Lexical
import all JsonProtoSpec.Grammar

/-!
# A compact JWS the translated verifier accepts

The RFC 8037 A.1 key signs a JWS whose protected header names the fully
specified `Ed25519` algorithm and the type `JWT`, over the RFC 8037 A.4
payload, and a JWT with the same header and an empty claims set. The signature was computed with the RFC 8032 §6 reference code;
`signature_valid` checks it with RFC 8032 §5.1.7 (`CryptoSpec.ed25519Verify`).
Only `ProtoJoseAcceptance.lean` imports this module: the kernel computes the check.
-/

@[expose] public section

open Aeneas.Std Wire JoseProtoSpec

namespace JoseVerifyExample

/-- The protected header. -/
def header : Bytes := utf8 "{\"alg\":\"Ed25519\",\"typ\":\"JWT\"}"

/-- The header's members after escape processing. -/
def members : Object :=
  [(utf8 "alg", .text (utf8 "Ed25519")), (utf8 "typ", .text (utf8 "JWT"))]

open JsonProtoSpec in
/-- The JSON value RFC 8259 reads from the header. -/
def headerFields : List (List StringAtom × RfcValue) :=
  [([.scalar 'a', .scalar 'l', .scalar 'g'],
      .string [.scalar 'E', .scalar 'd', .scalar '2', .scalar '5', .scalar '5', .scalar '1',
        .scalar '9']),
    ([.scalar 't', .scalar 'y', .scalar 'p'], .string [.scalar 'J', .scalar 'W', .scalar 'T'])]

open JsonProtoSpec in
/-- The tokens RFC 8259 §§2–7 read from the header. -/
def headerTokens : List RfcToken :=
  [.leftBrace, .string [.scalar 'a', .scalar 'l', .scalar 'g'], .colon,
    .string [.scalar 'E', .scalar 'd', .scalar '2', .scalar '5', .scalar '5', .scalar '1',
      .scalar '9'], .comma,
    .string [.scalar 't', .scalar 'y', .scalar 'p'], .colon,
    .string [.scalar 'J', .scalar 'W', .scalar 'T'], .rightBrace]

/-- RFC 7515 §5.2 step 3: the header is a UTF-8 JSON object with these
members. -/
theorem header_object : JoseObject header members := by
  have htext : JsonProtoSpec.Rfc.JsonText (toByteArray header) (.object headerFields) := by
    exists "{\"alg\":\"Ed25519\",\"typ\":\"JWT\"}", headerTokens
    exact ⟨by decide +kernel, by decide +kernel,
      ⟨_, .object (.firstMember .string (.moreMembers .string .closeMembers))⟩⟩
  exact ⟨headerFields, htext, by decide +kernel⟩

/-- The signature of the RFC 8037 A.1 key over the signing input. -/
def signature : Bytes := CryptoSpec.hex ("9ce7908edd430317c243171953c93f15c98c01a624455701a83a6fb7b559f320" ++
  "8a5d2fc8dd5796039b796c786b89e359cb057e4749f5a69224669a172786720f")

theorem signature_length : signature.length = 64 := by decide +kernel

theorem public_key_length : Satisfiable.publicKey.length = 32 := by decide +kernel

/-- RFC 8032 §5.1.7 accepts the signature, with the cofactored equation. -/
theorem signature_valid :
    CryptoSpec.ed25519Verify true Satisfiable.publicKey
      (signingInput base64url header Satisfiable.payload) signature = true := by
  decide +kernel

/-- An empty JWT claims set. -/
def claims : Bytes := utf8 "{}"

/-- RFC 7519 §7.2 step 9: the claims are a UTF-8 JSON object with no members. -/
theorem claims_object : JoseObject claims [] := by
  have htext : JsonProtoSpec.Rfc.JsonText (toByteArray claims) (.object []) := by
    exists "{}", [.leftBrace, .rightBrace]
    exact ⟨by decide +kernel, by decide +kernel, ⟨_, .object .emptyMembers⟩⟩
  exact ⟨[], htext, by decide +kernel⟩

/-- The signature of the RFC 8037 A.1 key over the JWT's signing input. -/
def jwtSignature : Bytes := CryptoSpec.hex ("c311f64d04f611783422f262ce0dc887bb8403aa4e697b71ecad2ffaedce8c24" ++
  "204aa74c5977a1d988efa306e3d04816ef3c833c465d71372b042ebafbbc1b03")

theorem jwt_signature_length : jwtSignature.length = 64 := by decide +kernel

/-- RFC 8032 §5.1.7 accepts the JWT's signature, with the cofactored equation. -/
theorem jwt_signature_valid :
    CryptoSpec.ed25519Verify true Satisfiable.publicKey
      (signingInput base64url header claims) jwtSignature = true := by
  decide +kernel

end JoseVerifyExample
