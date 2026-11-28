import RfcRequirements.Command
import TcpProtoSpec
import TcpProtoSpec.Endpoint
import TcpProtoSpec.NewReno

/-! # RFC 5681

TCP congestion control: every sentence with a BCP 14 MUST, SHALL, SHOULD, REQUIRED or RECOMMENDED.

Each row: the requirement's ID and its text, as `#rfc_document` finds them
in `rfc/texts/rfc5681.txt`, then the rfc/ rules that state it, `missing`, or
`not_applicable` with the RFC's reason (see `RfcRequirements/Command.lean`).
-/

#rfc_document "RFC 5681" "rfc5681.txt" "upper"

#rfc_requirement "RFC 5681" "§1 s12"
  "The key words \"MUST\", \"MUST NOT\", \"REQUIRED\", \"SHALL\", \"SHALL NOT\", \"SHOULD\", \"SHOULD NOT\", \"RECOMMENDED\", \"MAY\", and \"OPTIONAL\" in this document are to be interpreted as described in [RFC2119]." => not_applicable "RFC 5681 §1: defines the BCP 14 keywords ('are to be interpreted as described in [RFC2119]'); places no requirement on the protocol"

#rfc_requirement "RFC 5681" "§2 s13"
  "At any given time, a TCP MUST NOT send data with a sequence number higher than the sum of the highest acknowledged sequence number and the minimum of cwnd and rwnd." => stated TcpProtoSpec.CwndBoundOk

#rfc_requirement "RFC 5681" "§3 s2"
  "In some situations, it may be beneficial for a TCP sender to be more conservative than the algorithms allow; however, a TCP MUST NOT be more aggressive than the following algorithms allow (that is, MUST NOT send data when the value of cwnd computed by the following algorithms would not allow the data to be sent)." => stated TcpProtoSpec.CongestionStepOk TcpProtoSpec.CwndBoundOk

#rfc_requirement "RFC 5681" "§3.1 s1"
  "The slow start and congestion avoidance algorithms MUST be used by a TCP sender to control the amount of outstanding data being injected into the network." => stated TcpProtoSpec.CongestionRecordsOk TcpProtoSpec.CongestionStepOk TcpProtoSpec.CaPerRttOk TcpProtoSpec.CwndBoundOk

#rfc_requirement "RFC 5681" "§3.1 s9"
  "IW, the initial value of cwnd, MUST be set using the following guidelines as an upper bound." => stated TcpProtoSpec.CongestionStepOk

#rfc_requirement "RFC 5681" "§3.1 s10"
  "If SMSS > 2190 bytes: IW = 2 * SMSS bytes and MUST NOT be more than 2 segments If (SMSS > 1095 bytes) and (SMSS <= 2190 bytes): IW = 3 * SMSS bytes and MUST NOT be more than 3 segments if SMSS <= 1095 bytes: IW = 4 * SMSS bytes and MUST NOT be more than 4 segments As specified in [RFC3390], the SYN/ACK and the acknowledgment of the SYN/ACK MUST NOT increase the size of the congestion window." => stated TcpProtoSpec.CongestionStepOk TcpProtoSpec.CwndBoundOk

#rfc_requirement "RFC 5681" "§3.1 s11"
  "Further, if the SYN or SYN/ACK is lost, the initial window used by a sender after a correctly transmitted SYN MUST be one segment consisting of at most SMSS bytes." => stated TcpProtoSpec.CongestionStepOk TcpProtoSpec.CwndBoundOk

#rfc_requirement "RFC 5681" "§3.1 s13"
  "When initial congestion windows of more than one segment are implemented along with Path MTU Discovery [RFC1191], and the MSS being used is found to be too large, the congestion window cwnd SHOULD be reduced to prevent large bursts of smaller segments." => missing

#rfc_requirement "RFC 5681" "§3.1 s14"
  "Specifically, cwnd SHOULD be reduced by the ratio of the old segment size to the new segment size." => missing

-- partial: CongestionStepOk and CongestionRecordsOk state ssthresh reduced to at most equation (4) on congestion; an arbitrarily high initial ssthresh (SHOULD) is not stated
#rfc_requirement "RFC 5681" "§3.1 s15"
  "The initial value of ssthresh SHOULD be set arbitrarily high (e.g., to the size of the largest possible advertised window), but ssthresh MUST be reduced in response to congestion." => missing

#rfc_requirement "RFC 5681" "§3.1 s31"
  "* MAY increment cwnd by SMSS bytes * SHOULD increment cwnd per equation (2) once per RTT * MUST NOT increment cwnd by more than SMSS bytes We note that [RFC3465] allows for cwnd increases of more than SMSS bytes for incoming acknowledgments during slow start on an experimental basis; however, such behavior is not allowed as part of the standard." => stated TcpProtoSpec.CongestionStepOk TcpProtoSpec.NewReno.Equation2Ok

#rfc_requirement "RFC 5681" "§3.1 s32"
  "The RECOMMENDED way to increase cwnd during congestion avoidance is to count the number of bytes that have been acknowledged by ACKs for new data." => missing

#rfc_requirement "RFC 5681" "§3.1 s35"
  "Note that during congestion avoidance, cwnd MUST NOT be increased by more than SMSS bytes per RTT." => stated TcpProtoSpec.CaPerRttOk

#rfc_requirement "RFC 5681" "§3.1 s43"
  "If the above formula yields 0, the result SHOULD be rounded up to 1 byte." => missing

#rfc_requirement "RFC 5681" "§3.1 s48"
  "When a TCP sender detects segment loss using the retransmission timer and the given segment has not yet been resent by way of the retransmission timer, the value of ssthresh MUST be set to no more than the value given in equation (4):" => stated TcpProtoSpec.CongestionStepOk TcpProtoSpec.CongestionRecordsOk

#rfc_requirement "RFC 5681" "§3.1 s53"
  "Furthermore, upon a timeout (as specified in [RFC2988]) cwnd MUST be set to no more than the loss window, LW, which equals 1 full-sized segment (regardless of the value of IW)." => stated TcpProtoSpec.CongestionStepOk TcpProtoSpec.CongestionRecordsOk

#rfc_requirement "RFC 5681" "§3.2 s1"
  "A TCP receiver SHOULD send an immediate duplicate ACK when an out- of-order segment arrives." => stated TcpProtoSpec.AckPromptOk

#rfc_requirement "RFC 5681" "§3.2 s8"
  "In addition, a TCP receiver SHOULD send an immediate ACK when the incoming segment fills in all or part of a gap in the sequence space." => stated TcpProtoSpec.AckPromptOk

#rfc_requirement "RFC 5681" "§3.2 s10"
  "The TCP sender SHOULD use the \"fast retransmit\" algorithm to detect and repair loss, based on incoming duplicate ACKs." => stated TcpProtoSpec.FastRetransmitUsedOk

-- partial: CwndBoundOk permits limited transmit up to cwnd plus 2*SMSS within the advertised window; sending it (SHOULD) is not required
#rfc_requirement "RFC 5681" "§3.2 s19"
  "On the first and second duplicate ACKs received at a sender, a TCP SHOULD send a segment of previously unsent data per [RFC3042] provided that the receiver's advertised window allows, the total FlightSize would remain less than or equal to cwnd plus 2*SMSS, and that new data is available for transmission." => missing

#rfc_requirement "RFC 5681" "§3.2 s20"
  "Further, the TCP sender MUST NOT change cwnd to reflect these two segments [RFC3042]." => stated TcpProtoSpec.CongestionStepOk

#rfc_requirement "RFC 5681" "§3.2 s21"
  "Note that a sender using SACK [RFC2018] MUST NOT send new data unless the incoming duplicate acknowledgment contains new SACK information." => stated TcpProtoSpec.CwndBoundOk TcpProtoSpec.sackAgreed

#rfc_requirement "RFC 5681" "§3.2 s23"
  "When the third duplicate ACK is received, a TCP MUST set ssthresh to no more than the value given in equation (4)." => stated TcpProtoSpec.CongestionStepOk

#rfc_requirement "RFC 5681" "§3.2 s24"
  "When [RFC3042] is in use, additional data sent in limited transmit MUST NOT be included in this calculation." => stated TcpProtoSpec.CongestionStepOk

#rfc_requirement "RFC 5681" "§3.2 s26"
  "The lost segment starting at SND.UNA MUST be retransmitted and cwnd set to ssthresh plus 3*SMSS." => stated TcpProtoSpec.CongestionStepOk TcpProtoSpec.FastRetransmitUsedOk

#rfc_requirement "RFC 5681" "§3.2 s29"
  "For each additional duplicate ACK received (after the third), cwnd MUST be incremented by SMSS." => stated TcpProtoSpec.CongestionStepOk

#rfc_requirement "RFC 5681" "§3.2 s35"
  "When previously unsent data is available and the new value of cwnd and the receiver's advertised window allow, a TCP SHOULD send 1*SMSS bytes of previously unsent data." => missing

#rfc_requirement "RFC 5681" "§3.2 s37"
  "When the next ACK arrives that acknowledges previously unacknowledged data, a TCP MUST set cwnd to ssthresh (the value set in step 2)." => stated TcpProtoSpec.CongestionStepOk TcpProtoSpec.CongestionRecordsOk

#rfc_requirement "RFC 5681" "§4.1 s13"
  "Therefore, a TCP SHOULD set cwnd to no more than RW before beginning transmission if the TCP has not sent data in an interval exceeding the retransmission timeout." => stated TcpProtoSpec.IdleRestartOk TcpProtoSpec.IdleRestartStepOk

-- partial: AckDeadlinesOk and AckPromptOk state the bounds of the delayed ACK algorithm; that delayed ACKs are used (SHOULD) is not stated
#rfc_requirement "RFC 5681" "§4.2 s1"
  "The delayed ACK algorithm specified in [RFC1122] SHOULD be used by a TCP receiver." => missing

#rfc_requirement "RFC 5681" "§4.2 s2"
  "When using delayed ACKs, a TCP receiver MUST NOT excessively delay acknowledgments." => stated TcpProtoSpec.AckDeadlinesOk

#rfc_requirement "RFC 5681" "§4.2 s3"
  "Specifically, an ACK SHOULD be generated for at least every second full-sized segment, and MUST be generated within 500 ms of the arrival of the first unacknowledged packet." => stated TcpProtoSpec.AckPromptOk TcpProtoSpec.AckDeadlinesOk

#rfc_requirement "RFC 5681" "§4.2 s4"
  "The requirement that an ACK \"SHOULD\" be generated for at least every second full-sized segment is listed in [RFC1122] in one place as a SHOULD and another as a MUST." => not_applicable "RFC 5681 §4.2: describes history ('is listed in [RFC1122] in one place as a SHOULD and another as a MUST'); places no requirement"

#rfc_requirement "RFC 5681" "§4.2 s5"
  "Here we unambiguously state it is a SHOULD." => not_applicable "RFC 5681 §4.2: fixes the keyword level of the every-second-segment rule of §4.2 s3 ('Here we unambiguously state it is a SHOULD'); it adds no requirement of its own"

#rfc_requirement "RFC 5681" "§4.2 s6"
  "We also emphasize that this is a SHOULD, meaning that an implementor should indeed only deviate from this requirement after careful consideration of the implications." => not_applicable "RFC 5681 §4.2: explains the keyword level of §4.2 s3 ('We also emphasize that this is a SHOULD, meaning ...'); it adds no requirement of its own"

#rfc_requirement "RFC 5681" "§4.2 s15"
  "Finally, we repeat that an ACK MUST NOT be delayed for more than 500 ms waiting on a second full-sized segment to arrive." => stated TcpProtoSpec.AckDeadlinesOk

#rfc_requirement "RFC 5681" "§4.2 s16"
  "Out-of-order data segments SHOULD be acknowledged immediately, in order to accelerate loss recovery." => stated TcpProtoSpec.AckPromptOk

#rfc_requirement "RFC 5681" "§4.2 s17"
  "To trigger the fast retransmit algorithm, the receiver SHOULD send an immediate duplicate ACK when it receives a data segment above a gap in the sequence space." => stated TcpProtoSpec.AckPromptOk

#rfc_requirement "RFC 5681" "§4.2 s18"
  "To provide feedback to senders recovering from losses, the receiver SHOULD send an immediate ACK when it receives a data segment that fills in all or part of a gap in the sequence space." => stated TcpProtoSpec.AckPromptOk

#rfc_requirement "RFC 5681" "§4.2 s19"
  "A TCP receiver MUST NOT generate more than one ACK for every incoming segment, other than to update the offered window as the receiving application consumes new data (see [RFC813] and page 42 of [RFC793])." => stated TcpProtoSpec.AckCountOk

#rfc_requirement "RFC 5681" "§4.3 s5"
  "That is, when the first loss in a window of data is detected, ssthresh MUST be set to no more than the value given by equation (4)." => stated TcpProtoSpec.LossRecoveryOk

#rfc_requirement "RFC 5681" "§4.3 s6"
  "Second, until all lost segments in the window of data in question are repaired, the number of segments transmitted in each RTT MUST be no more than half the number of outstanding segments when the loss was detected." => stated TcpProtoSpec.LossRecoveryOk

#rfc_requirement "RFC 5681" "§4.3 s7"
  "Finally, after all loss in the given window of segments has been successfully retransmitted, cwnd MUST be set to no more than ssthresh and congestion avoidance MUST be used to further increase cwnd." => stated TcpProtoSpec.LossRecoveryOk TcpProtoSpec.CongestionStepOk

#rfc_requirement "RFC 5681" "§4.3 s8"
  "Loss in two successive windows of data, or the loss of a retransmission, should be taken as two indications of congestion and, therefore, cwnd (and ssthresh) MUST be lowered twice in this case." => stated TcpProtoSpec.LossRecoveryOk

#rfc_requirement "RFC 5681" "§7 s5"
  "The recommended initial value for ssthresh has been changed to say that it SHOULD be arbitrarily high, where it was previously MAY." => not_applicable "RFC 5681 §7: describes a change from RFC 2581 ('has been changed to say that it SHOULD be arbitrarily high, where it was previously MAY'); the requirement itself is §3.1 s15"

#rfc_requirements "RFC 5681"
