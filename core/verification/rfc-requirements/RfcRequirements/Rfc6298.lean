import RfcRequirements.Command
import TcpProtoSpec
import TcpProtoSpec.Endpoint

/-! # RFC 6298

TCP's retransmission timer: every sentence with a BCP 14 MUST, SHALL, SHOULD, REQUIRED or RECOMMENDED.

Each row: the requirement's ID and its text, as `#rfc_document` finds them
in `rfc/texts/rfc6298.txt`, then the rfc/ rules that state it, `missing`, or
`not_applicable` with the RFC's reason (see `RfcRequirements/Command.lean`).
-/

#rfc_document "RFC 6298" "rfc6298.txt" "upper"

#rfc_requirement "RFC 6298" "§front s3"
  "It expands on the discussion in Section 4.2.3.1 of RFC 1122 and upgrades the requirement of supporting the algorithm from a SHOULD to a MUST." => not_applicable "RFC 6298 Abstract: describes what the document does relative to RFC 1122 ('It expands on ... and upgrades the requirement ... from a SHOULD to a MUST'); the requirements themselves are §§2-5"

#rfc_requirement "RFC 6298" "§1 s5"
  "In addition, this document expands on the discussion in Section 4.2.3.1 of RFC 1122 and upgrades the requirement of supporting the algorithm from a SHOULD to a MUST." => not_applicable "RFC 6298 §1: describes what the document does relative to RFC 1122 ('this document expands on ... and upgrades the requirement ... from a SHOULD to a MUST'); the requirements themselves are §§2-5"

#rfc_requirement "RFC 6298" "§1 s9"
  "However, a TCP MUST NOT be more aggressive than the following algorithms allow." => stated TcpProtoSpec.RetransmitTimingOk

#rfc_requirement "RFC 6298" "§1 s11"
  "The key words \"MUST\", \"MUST NOT\", \"REQUIRED\", \"SHALL\", \"SHALL NOT\", \"SHOULD\", \"SHOULD NOT\", \"RECOMMENDED\", \"MAY\", and \"OPTIONAL\" in this document are to be interpreted as described in [Bra97]." => not_applicable "RFC 6298 §1: defines the BCP 14 keywords ('are to be interpreted as described in [Bra97]'); places no requirement on the protocol"

#rfc_requirement "RFC 6298" "§2 s4"
  "(2.1) Until a round-trip time (RTT) measurement has been made for a segment sent between the sender and receiver, the sender SHOULD set RTO <- 1 second, though the \"backing off\" on repeated retransmission discussed in (5.5) still applies." => stated TcpProtoSpec.EndpointConfig.Recommended TcpProtoSpec.RetransmitTimingOk

#rfc_requirement "RFC 6298" "§2 s8"
  "(2.2) When the first RTT measurement R is made, the host MUST set SRTT <- R RTTVAR <- R/2 RTO <- SRTT + max (G, K*RTTVAR)" => stated TcpProtoSpec.RetransmitTimingOk

#rfc_requirement "RFC 6298" "§2 s10"
  "(2.3) When a subsequent RTT measurement R' is made, a host MUST set RTTVAR <- (1 - beta) * RTTVAR + beta * |SRTT - R'| SRTT <- (1 - alpha) * SRTT + alpha * R'" => stated TcpProtoSpec.RetransmitTimingOk

#rfc_requirement "RFC 6298" "§2 s12"
  "That is, updating RTTVAR and SRTT MUST be computed in the above order." => stated TcpProtoSpec.RetransmitTimingOk

#rfc_requirement "RFC 6298" "§2 s13"
  "The above SHOULD be computed using alpha=1/8 and beta=1/4 (as suggested in [JK88])." => stated TcpProtoSpec.EndpointConfig.Recommended TcpProtoSpec.RetransmitTimingOk

#rfc_requirement "RFC 6298" "§2 s14"
  "After the computation, a host MUST update RTO <- SRTT + max (G, K*RTTVAR)" => stated TcpProtoSpec.RetransmitTimingOk

#rfc_requirement "RFC 6298" "§2 s15"
  "(2.4) Whenever RTO is computed, if it is less than 1 second, then the RTO SHOULD be rounded up to 1 second." => stated TcpProtoSpec.EndpointConfig.Recommended TcpProtoSpec.RetransmitTimingOk

#rfc_requirement "RFC 6298" "§3 s1"
  "TCP MUST use Karn's algorithm [KP87] for taking RTT samples." => stated TcpProtoSpec.RttSamplesOk

#rfc_requirement "RFC 6298" "§3 s2"
  "That is, RTT samples MUST NOT be made using segments that were retransmitted (and thus for which it is ambiguous whether the reply was for the first instance of the packet or a later instance)." => stated TcpProtoSpec.RttSamplesOk

#rfc_requirement "RFC 6298" "§3 s7"
  "A TCP implementation MUST take at least one RTT measurement per RTT (unless that is not possible per Karn's algorithm)." => stated TcpProtoSpec.RttPerRttOk

#rfc_requirement "RFC 6298" "§4 s2"
  "However, if the K*RTTVAR term in the RTO calculation equals zero, the variance term MUST be rounded to G seconds (i.e., use the equation given in step 2.3)." => stated TcpProtoSpec.RetransmitTimingOk

#rfc_requirement "RFC 6298" "§5 s1"
  "An implementation MUST manage the retransmission timer(s) in such a way that a segment is never retransmitted too early, i.e., less than one RTO after the previous transmission of that segment." => stated TcpProtoSpec.RetransmitTimingOk

#rfc_requirement "RFC 6298" "§5 s2"
  "The following is the RECOMMENDED algorithm for managing the retransmission timer:" => stated TcpProtoSpec.TimerManagedOk TcpProtoSpec.RetransmitTimingOk

#rfc_requirement "RFC 6298" "§5 s8"
  "(5.5) The host MUST set RTO <- RTO * 2 (\"back off the timer\")." => stated TcpProtoSpec.RetransmitTimingOk

#rfc_requirement "RFC 6298" "§5 s11"
  "(5.7) If the timer expires awaiting the ACK of a SYN segment and the TCP implementation is using an RTO less than 3 seconds, the RTO MUST be re-initialized to 3 seconds when data transmission begins (i.e., after the three-way handshake completes)." => stated TcpProtoSpec.RetransmitTimingOk

#rfc_requirements "RFC 6298"
