module

public import JsonProtoSpec.Base64
public import JsonProtoSpec.Decision
public import JsonProtoSpec.Lexical
import all JsonProtoSpec.Base64
import all JsonProtoSpec.Decision
import all JsonProtoSpec.Lexical
import all JsonProtoSpec.Grammar

@[expose] public section

/-! RFC 7519 §3.1, the example JWT, read through RFC 7519 §7.2 as erratum 8225
corrects it: the Message is the base64url decoding of the JWS Payload, and the
Message itself is the JSON claims object. -/

namespace JoseProtoSpec.Examples

/- RFC text (verbatim):
RFC 7519 3.1:
     The following octet sequence, which is the UTF-8 representation used
     in this example for the JWT Claims Set above, is the JWS Payload:

     [123, 34, 105, 115, 115, 34, 58, 34, 106, 111, 101, 34, 44, 13, 10,
     32, 34, 101, 120, 112, 34, 58, 49, 51, 48, 48, 56, 49, 57, 51, 56,
     48, 44, 13, 10, 32, 34, 104, 116, 116, 112, 58, 47, 47, 101, 120, 97,
     109, 112, 108, 101, 46, 99, 111, 109, 47, 105, 115, 95, 114, 111,
     111, 116, 34, 58, 116, 114, 117, 101, 125]
-/
/- States no RFC rule: test value, the RFC 7519 §3.1 JWS Payload octets. -/
def claimsOctets : List Nat :=
  [123, 34, 105, 115, 115, 34, 58, 34, 106, 111, 101, 34, 44, 13, 10,
   32, 34, 101, 120, 112, 34, 58, 49, 51, 48, 48, 56, 49, 57, 51, 56,
   48, 44, 13, 10, 32, 34, 104, 116, 116, 112, 58, 47, 47, 101, 120, 97,
   109, 112, 108, 101, 46, 99, 111, 109, 47, 105, 115, 95, 114, 111,
   111, 116, 34, 58, 116, 114, 117, 101, 125]

/- RFC text (verbatim):
RFC 7519 3.1:
     Base64url encoding the JWS Payload yields this encoded JWS Payload
     (with line breaks for display purposes only):

       eyJpc3MiOiJqb2UiLA0KICJleHAiOjEzMDA4MTkzODAsDQogImh0dHA6Ly
       9leGFtcGxlLmNvbS9pc19yb290Ijp0cnVlfQ
-/
/- States no RFC rule: test value, the RFC 7519 §3.1 encoded JWS Payload. -/
def encodedPayload : List Nat :=
  ("eyJpc3MiOiJqb2UiLA0KICJleHAiOjEzMDA4MTkzODAsDQogImh0dHA6Ly" ++
    "9leGFtcGxlLmNvbS9pc19yb290Ijp0cnVlfQ").toList.map Char.toNat

/-- Step 7: the Message is the base64url decoding of the JWS Payload, and it
is the claims octets RFC 7519 §3.1 prints. -/
theorem rfc7519_section_3_1_payload :
    JsonProtoSpec.Base64.decode encodedPayload = some claimsOctets := by
  decide

/-- Corrected step 9: those octets are a complete JSON text, read by the
RFC 8259 grammar as one value. -/
theorem rfc7519_section_3_1_claims_json :
    ((JsonProtoSpec.rfcTokens (claimsOctets.map Char.ofNat)).bind
      JsonProtoSpec.readDocument).isSome = true := by
  decide

/-- The printed step 9, a second base64url decoding of the Message, refuses
the example: the claims octets are not base64url. -/
theorem rfc7519_section_3_1_second_decode_fails :
    JsonProtoSpec.Base64.decode claimsOctets = none := by
  decide

end JoseProtoSpec.Examples
