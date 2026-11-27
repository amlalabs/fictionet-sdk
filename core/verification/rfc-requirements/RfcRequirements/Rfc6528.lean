import RfcRequirements.Command
import TcpProtoSpec
import TcpProtoSpec.Endpoint

/-! # RFC 6528

Defending against sequence number attacks: every sentence with a BCP 14
MUST, SHALL, SHOULD, REQUIRED or RECOMMENDED.

Each row: the requirement's ID and its text, as `#rfc_document` finds them
in `rfc/texts/rfc6528.txt`, then the rfc/ rules that state it, `missing`, or
`not_applicable` with the RFC's reason (see `RfcRequirements/Command.lean`).
-/

#rfc_document "RFC 6528" "rfc6528.txt" "upper"

#rfc_requirement "RFC 6528" "§1 s11"
  "The key words \"MUST\", \"MUST NOT\", \"REQUIRED\", \"SHALL\", \"SHALL NOT\", \"SHOULD\", \"SHOULD NOT\", \"RECOMMENDED\", \"MAY\", and \"OPTIONAL\" in this document are to be interpreted as described in RFC 2119 [RFC2119]." => not_applicable "RFC 6528 §1: the conventions of the document, not a requirement on an implementation"

#rfc_requirement "RFC 6528" "§3 s1"
  "TCP SHOULD generate its Initial Sequence Numbers with the expression:" => stated TcpProtoSpec.IsnFormulaOk TcpProtoSpec.IsnClockOk

-- TcpProtoSpec.IsnKeyedOk (in ValidTrace) states that F() depends on the secret and on the connection and that the timer M does not; that F() on one connection does not determine it on another is the named assumption TcpProtoSpec.IsnPrfOk, which a claim takes as a hypothesis
#rfc_requirement "RFC 6528" "§3 s4"
  "F() MUST NOT be computable from the outside, or an attacker could still guess at sequence numbers from the ISN used for some other connection." => stated TcpProtoSpec.IsnKeyedOk TcpProtoSpec.IsnPrfOk

#rfc_requirement "RFC 6528" "§4 s3"
  "If random numbers are used as the sole source of the secret, they MUST be chosen in accordance with the recommendations given in [RFC4086]." => not_applicable "RFC 6528 §4: conditioned on 'If random numbers are used as the sole source of the secret'; the stack draws no secret, it takes the key as a configuration input (LocalConfig.isnOffset; the TCP layer's key binder), so how the key is drawn is the integrator's"

#rfc_requirements "RFC 6528"
