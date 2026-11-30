module

public import Jose.Witnesses.Fixtures
public import JsonProtoSpec.Base64
import all JsonProtoSpec.Base64
public import JsonProtoSpec.Decision
import all JsonProtoSpec.Decision
public import JsonProtoSpec.Grammar
import all JsonProtoSpec.Grammar
public import JsonProtoSpec.Lexical
import all JsonProtoSpec.Lexical

section

@[expose] public section

namespace JoseProtoSpec.Examples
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

end
