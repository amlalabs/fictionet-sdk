import RfcRequirements.Command
import TcpProtoSpec
import TcpProtoSpec.Endpoint

/-! # RFC 5961

TCP blind in-window attacks: every sentence with a BCP 14 MUST, SHALL,
SHOULD, REQUIRED or RECOMMENDED.

Each row: the requirement's ID and its text, as `#rfc_document` finds them
in `rfc/texts/rfc5961.txt`, then the rfc/ rules that state it, `missing`, or
`not_applicable` with the RFC's reason (see `RfcRequirements/Command.lean`).
-/

#rfc_document "RFC 5961" "rfc5961.txt" "upper"

#rfc_requirement "RFC 5961" "§1.1 s2"
  "The mitigations suggested in this document SHOULD be implemented in devices that regularly need to maintain TCP connections of the kind most vulnerable to the attacks described in this document." => stated TcpProtoSpec.LocalConfig.rfc5961Rst TcpProtoSpec.LocalConfig.rfc5961Syn TcpProtoSpec.LocalConfig.rfc5961Ack

#rfc_requirement "RFC 5961" "§2 s1"
  "The key words \"MUST\", \"MUST NOT\", \"REQUIRED\", \"SHALL\", \"SHALL NOT\", \"SHOULD\", \"SHOULD NOT\", \"RECOMMENDED\", \"MAY\", and \"OPTIONAL\" in this document are to be interpreted as described in [RFC2119]." => not_applicable "RFC 5961 §2: the conventions of the document, not a requirement on an implementation"

#rfc_requirement "RFC 5961" "§3.2 s4"
  "Instead, implementations SHOULD implement the following steps in place of those specified in [RFC0793] (as listed above)." => stated TcpProtoSpec.SyncedActionOk TcpProtoSpec.ActionOk TcpProtoSpec.LocalConfig.rfc5961Rst

#rfc_requirement "RFC 5961" "§3.2 s6"
  "2) If the RST bit is set and the sequence number exactly matches the next expected sequence number (RCV.NXT), then TCP MUST reset the connection." => stated TcpProtoSpec.SyncedActionOk TcpProtoSpec.ActionOk

#rfc_requirement "RFC 5961" "§3.2 s7"
  "3) If the RST bit is set and the sequence number does not exactly match the next expected sequence value, yet is within the current receive window (RCV.NXT < SEG.SEQ < RCV.NXT+RCV.WND), TCP MUST send an acknowledgment (challenge ACK):" => stated TcpProtoSpec.SyncedActionOk TcpProtoSpec.ChallengeOk TcpProtoSpec.ChallengeThrottleOk

#rfc_requirement "RFC 5961" "§3.2 s9"
  "After sending the challenge ACK, TCP MUST drop the unacceptable segment and stop processing the incoming packet further." => stated TcpProtoSpec.ChallengeOk TcpProtoSpec.SyncedActionOk

#rfc_requirement "RFC 5961" "§3.2 s15"
  "In all other cases, where the SEQ-field does not match and is outside the window, the receiver MUST silently discard the segment." => stated TcpProtoSpec.SyncedActionOk TcpProtoSpec.ActionOk

#rfc_requirement "RFC 5961" "§3.2 s17"
  "In all other cases the receiver MUST silently discard the segment." => stated TcpProtoSpec.ActionOk

#rfc_requirement "RFC 5961" "§4.2 s4"
  "Instead, the handling of the SYN in the synchronized state SHOULD be performed as follows:" => stated TcpProtoSpec.SyncedActionOk TcpProtoSpec.ActionOk TcpProtoSpec.LocalConfig.rfc5961Syn

#rfc_requirement "RFC 5961" "§4.2 s5"
  "1) If the SYN bit is set, irrespective of the sequence number, TCP MUST send an ACK (also referred to as challenge ACK) to the remote peer:" => stated TcpProtoSpec.SyncedActionOk TcpProtoSpec.ActionOk TcpProtoSpec.ChallengeOk TcpProtoSpec.ChallengeThrottleOk

#rfc_requirement "RFC 5961" "§4.2 s7"
  "After sending the acknowledgment, TCP MUST drop the unacceptable segment and stop processing further." => stated TcpProtoSpec.ChallengeOk TcpProtoSpec.SyncedActionOk

#rfc_requirement "RFC 5961" "§4.2 s12"
  "Upon receipt of a valid RST, the local TCP endpoint MUST terminate its connection." => stated TcpProtoSpec.SyncedActionOk TcpProtoSpec.CloseOk

#rfc_requirement "RFC 5961" "§5.2 s2"
  "TCP stacks that implement this mitigation MUST add an additional input check to any incoming segment." => stated TcpProtoSpec.SyncedActionOk TcpProtoSpec.LocalConfig.rfc5961Ack

#rfc_requirement "RFC 5961" "§5.2 s4"
  "All incoming segments whose ACK value doesn't satisfy the above condition MUST be discarded and an ACK sent back." => stated TcpProtoSpec.SyncedActionOk

#rfc_requirement "RFC 5961" "§6 s1"
  "As described in the above sections, recommendation levels for RST, SYN, and DATA are tagged as SHOULD, SHOULD, and MAY, respectively." => not_applicable "RFC 5961 §6: restates the levels of §§3-5, whose rows are above"

-- The limit may be the connection's (ChallengeThrottleOk, set by setChallengeLimit/setChallengeInterval) or the host's (LocalConfig.hostChallengeLimit; RxDecision.hostThrottled, which the host rule HostCalls.HostChallengeThrottleOk in core/verification/rfc-form allows only once that many challenge ACKs of all the host's connections went out in the interval; cold audit row 7)
#rfc_requirement "RFC 5961" "§7 s4"
  "2) The values for both the time and number of ACKs SHOULD be tunable by the system administrator to accommodate different perceived levels of threat and/or system resources." => stated TcpProtoSpec.ChallengeThrottleOk TcpProtoSpec.RxDecision.hostThrottled

#rfc_requirement "RFC 5961" "§7 s7"
  "An implementation SHOULD include an ACK throttling mechanism to be conservative." => stated TcpProtoSpec.LocalConfig.ackThrottle TcpProtoSpec.ChallengeThrottleOk

#rfc_requirement "RFC 5961" "§7 s11"
  "The time limit SHOULD be tunable to help timeout brute force attacks faster than a potential legitimate flood of RSTs." => stated TcpProtoSpec.ChallengeThrottleOk

#rfc_requirements "RFC 5961"
