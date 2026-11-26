import RfcRequirements.Command
import TcpProtoSpec
import TcpProtoSpec.Endpoint

/-! # RFC 6093

The TCP urgent mechanism: every sentence with a BCP 14 MUST, SHALL, SHOULD,
REQUIRED or RECOMMENDED.

Each row: the requirement's ID and its text, as `#rfc_document` finds them
in `rfc/texts/rfc6093.txt`, then the rfc/ rules that state it, `missing`, or
`not_applicable` with the RFC's reason (see `RfcRequirements/Command.lean`).
-/

#rfc_document "RFC 6093" "rfc6093.txt" "upper"

#rfc_requirement "RFC 6093" "§1 s12"
  "The key words \"MUST\", \"MUST NOT\", \"REQUIRED\", \"SHALL\", \"SHALL NOT\", \"SHOULD\", \"SHOULD NOT\", \"RECOMMENDED\", \"MAY\", and \"OPTIONAL\" in this document are to be interpreted as described in RFC 2119 [RFC2119]." => not_applicable "RFC 6093 §1: the conventions of the document, not a requirement on an implementation"

#rfc_requirement "RFC 6093" "§2.3 s2"
  "In this respect, Section 4.2.2.4 (page 84) of RFC 1122 [RFC1122] explicitly states that \"A TCP MUST support a sequence of urgent data of any length\"." => stated TcpProtoSpec.SendUrgentOk TcpProtoSpec.UrgentReportOk TcpProtoSpec.SendRules

#rfc_requirement "RFC 6093" "§3.3 s1"
  "While Section 4.2.2.4 (page 84) of RFC 1122 explicitly states that \"A TCP MUST support a sequence of urgent data of any length\", in practice, all those implementations that interpret TCP urgent indications as a mechanism for sending \"out-of-band\" data keep a buffer of a single byte for storing the \"last byte of urgent data\"." => stated TcpProtoSpec.SendUrgentOk TcpProtoSpec.UrgentReportOk TcpProtoSpec.SendRules

#rfc_requirement "RFC 6093" "§5 s1"
  "As a result of the issues discussed in Section 3.2 and Section 3.4, new applications SHOULD NOT employ the TCP urgent mechanism." => not_applicable "RFC 6093 §5: a requirement on applications, not on the TCP implementation"

#rfc_requirement "RFC 6093" "§5 s2"
  "However, TCP implementations MUST still include support for the urgent mechanism such that existing applications can still use it." => stated TcpProtoSpec.SendUrgentOk TcpProtoSpec.UrgentReportOk TcpProtoSpec.SendRules

#rfc_requirement "RFC 6093" "§6 s1"
  "Even though applications SHOULD NOT employ the urgent mechanism, applications that still decide to employ it MUST set the SO_OOBINLINE socket option, such that \"urgent data\" is delivered in line, as intended by the IETF specifications." => not_applicable "RFC 6093 §6: a requirement on applications (set SO_OOBINLINE); the TCP service here has no out-of-band delivery, urgent octets are read in line from the stream like any other"

#rfc_requirements "RFC 6093"
