import RfcRequirements.Command
import TcpProtoSpec
import TcpProtoSpec.Endpoint

/-! # RFC 6691

TCP options and the Maximum Segment Size: every sentence with a BCP 14 MUST,
SHALL, SHOULD, REQUIRED or RECOMMENDED.

Each row: the requirement's ID and its text, as `#rfc_document` finds them
in `rfc/texts/rfc6691.txt`, then the rfc/ rules that state it, `missing`, or
`not_applicable` with the RFC's reason (see `RfcRequirements/Command.lean`).
-/

#rfc_document "RFC 6691" "rfc6691.txt" "upper"

#rfc_requirement "RFC 6691" "§1.1 s1"
  "The key words \"MUST\", \"MUST NOT\", \"REQUIRED\", \"SHALL\", \"SHALL NOT\", \"SHOULD\", \"SHOULD NOT\", \"RECOMMENDED\", \"MAY\", and \"OPTIONAL\" in this document are to be interpreted as described in RFC 2119 [RFC2119]." => not_applicable "RFC 6691 §1.1: the conventions of the document, not a requirement on an implementation"

#rfc_requirement "RFC 6691" "§2 s1"
  "When calculating the value to put in the TCP MSS option, the MTU value SHOULD be decreased by only the size of the fixed IP and TCP headers and SHOULD NOT be decreased to account for any possible IP or TCP options; conversely, the sender MUST reduce the TCP data length to account for any IP or TCP options that it is including in the packets that it sends." => stated TcpProtoSpec.MssFromSmallestMtuOk TcpProtoSpec.SendRules TcpProtoSpec.SegmentSizeOk TcpProtoSpec.SendOk

#rfc_requirement "RFC 6691" "§5.2 s5"
  "As a result, when the effective MTU of an interface varies, TCP SHOULD use the smallest effective MTU of the interface to calculate the value to advertise in the MSS option." => stated TcpProtoSpec.MssFromSmallestMtuOk

#rfc_requirement "RFC 6691" "§A s7"
  "If an MSS option is not received at connection setup, TCP MUST assume a default send MSS of 536 (576-40) [TCP:4]." => stated TcpProtoSpec.SendMss TcpProtoSpec.AgreedOk

#rfc_requirement "RFC 6691" "§A s20"
  "EMTU_R MUST be greater than or equal to 576, SHOULD be either configurable or indefinite, and SHOULD be greater than or equal to the MTU of the connected network(s)." => not_applicable "RFC 6691 Appendix A reproduces RFC 1122 §3.3.2 (IP reassembly) for reference; the requirement is RFC 1122's, mapped in RfcRequirements/Rfc1122.lean"

#rfc_requirement "RFC 6691" "§A s27"
  "Since it is guaranteed that any IP datagram that is larger than the MTU of the connected network will have to be fragmented to be received, implementations ignore the \"greater than or\" part of \"SHOULD be greater than or equal to the MTU of the connected network(s)\"." => not_applicable "RFC 6691 Appendix A: describes what implementations do with the RFC 1122 §3.3.2 text it quotes; no requirement of its own"

#rfc_requirements "RFC 6691"
