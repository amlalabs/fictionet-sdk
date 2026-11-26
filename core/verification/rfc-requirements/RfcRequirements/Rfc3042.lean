import RfcRequirements.Command
import TcpProtoSpec
import TcpProtoSpec.Endpoint

/-! # RFC 3042

Limited transmit: every sentence with a BCP 14 MUST, SHALL, SHOULD, REQUIRED or RECOMMENDED.
-/

#rfc_document "RFC 3042" "rfc3042.txt" "upper"

#rfc_requirement "RFC 3042" "§1.1 s1"
  "In this document, he key words \"MUST\", \"MUST NOT\", \"REQUIRED\", \"SHALL\", \"SHALL NOT\", \"SHOULD\", \"SHOULD NOT\", \"RECOMMENDED\", \"MAY\", AND \"OPTIONAL\" are to be interpreted as described in RFC 2119 [1] and indicate requirement levels for protocols." => not_applicable "RFC 3042 §1.1: defines the BCP 14 keywords ('are to be interpreted as described in RFC 2119'); places no requirement"

#rfc_requirement "RFC 3042" "§1.1 s2"
  "2 The Limited Transmit Algorithm When a TCP sender has previously unsent data queued for transmission it SHOULD use the Limited Transmit algorithm, which calls for a TCP sender to transmit new data upon the arrival of the first two consecutive duplicate ACKs when the following conditions are satisfied:" => missing

#rfc_requirement "RFC 3042" "§1.1 s6"
  "The congestion window (cwnd) MUST NOT be changed when these new segments are transmitted." => stated TcpProtoSpec.CongestionStepOk

#rfc_requirement "RFC 3042" "§1.1 s9"
  "Note: If the connection is using selective acknowledgments [RFC2018], the data sender MUST NOT send new segments in response to duplicate ACKs that contain no new SACK information, as a misbehaving receiver can generate such ACKs to trigger inappropriate transmission of data segments." => stated TcpProtoSpec.CwndBoundOk TcpProtoSpec.sackAgreed TcpProtoSpec.newSackInfo

#rfc_requirements "RFC 3042"
