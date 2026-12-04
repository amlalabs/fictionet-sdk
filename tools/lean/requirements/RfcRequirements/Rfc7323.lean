import RfcRequirements.Command
import TcpProtoSpec
import TcpProtoSpec.Endpoint

/-! # RFC 7323

TCP window scale, timestamps, PAWS: every sentence with a BCP 14 MUST, SHALL, SHOULD, REQUIRED or RECOMMENDED.

Each row: the requirement's ID and its text, as `#rfc_document` finds them
in `rfc/texts/rfc7323.txt`, then the rfc/ rules that state it, `missing`, or
`not_applicable` with the RFC's reason (see `RfcRequirements/Command.lean`).
-/

#rfc_document "RFC 7323" "rfc7323.txt" "upper"

#rfc_requirement "RFC 7323" "§1.4 s1"
  "The key words \"MUST\", \"MUST NOT\", \"REQUIRED\", \"SHALL\", \"SHALL NOT\", \"SHOULD\", \"SHOULD NOT\", \"RECOMMENDED\", \"MAY\", and \"OPTIONAL\" in this document are to be interpreted as described in [RFC2119]." => not_applicable "RFC 7323 §1.4: defines the BCP 14 keywords ('are to be interpreted as described in [RFC2119]'); places no requirement on the protocol"

#rfc_requirement "RFC 7323" "§2.2 s3"
  "Thus, a TCP that is prepared to scale windows SHOULD send the option, even if its own scale factor is 1 and the exponent 0." => missing

#rfc_requirement "RFC 7323" "§2.2 s9"
  "This option is an offer, not a promise; both sides MUST send Window Scale options in their <SYN> segments to enable window scaling in either direction." => stated TcpProtoSpec.AgreedOk TcpProtoSpec.windowScaleSeen

#rfc_requirement "RFC 7323" "§2.2 s15"
  "A Window Scale option in a segment without a SYN bit MUST be ignored." => stated TcpProtoSpec.AgreedOk TcpProtoSpec.windowScaleSeen

#rfc_requirement "RFC 7323" "§2.2 s16"
  "The window field in a segment where the SYN bit is set (i.e., a <SYN> or <SYN,ACK>) MUST NOT be scaled." => stated TcpProtoSpec.SendRules TcpProtoSpec.DataWindowOk

#rfc_requirement "RFC 7323" "§2.3 s3"
  "o If a TCP receives a <SYN> segment containing a Window Scale option, it SHOULD send its own Window Scale option in the <SYN,ACK> segment." => stated TcpProtoSpec.WsReplyOk

#rfc_requirement "RFC 7323" "§2.3 s4"
  "o The Window Scale option MUST be sent with shift.cnt = R, where R is the value that the TCP would like to use for its receive window." => stated TcpProtoSpec.SendRules

#rfc_requirement "RFC 7323" "§2.3 s5"
  "o Upon receiving a <SYN> segment with a Window Scale option containing shift.cnt = S, a TCP MUST set Snd.Wind.Shift to S and MUST set Rcv.Wind.Shift to R; otherwise, it MUST set both Snd.Wind.Shift and Rcv.Wind.Shift to zero." => stated TcpProtoSpec.AgreedOk

#rfc_requirement "RFC 7323" "§2.3 s6"
  "o The window field (SEG.WND) in the header of every incoming segment, with the exception of <SYN> segments, MUST be left- shifted by Snd.Wind.Shift bits before updating SND.WND:" => stated TcpProtoSpec.DataWindowOk

#rfc_requirement "RFC 7323" "§2.3 s8"
  "o The window field (SEG.WND) of every outgoing segment, with the exception of <SYN> segments, MUST be right-shifted by Rcv.Wind.Shift bits:" => stated TcpProtoSpec.SendRules

#rfc_requirement "RFC 7323" "§2.3 s14"
  "Thus, the shift count MUST be limited to 14 (which allows windows of 2^30 = 1 GiB)." => stated TcpProtoSpec.SendRules TcpProtoSpec.AgreedOk

-- the MUST (use 14) is AgreedOk through effectiveShift; logging the error (SHOULD) is not visible in the connection log
#rfc_requirement "RFC 7323" "§2.3 s15"
  "If a Window Scale option is received with a shift.cnt value larger than 14, the TCP SHOULD log the error but MUST use 14 instead of the specified value." => stated TcpProtoSpec.AgreedOk

#rfc_requirement "RFC 7323" "§2.4 s4"
  "Implementations MUST ensure that they handle a shrinking window, as specified in Section 4.2.2.16 of [RFC1122]." => stated TcpProtoSpec.DataWindowOk TcpProtoSpec.ZeroWindowProbed

#rfc_requirement "RFC 7323" "§2.4 s6"
  "1) The receiver MUST honor, as in window, any segment that would have been in window for any <ACK> sent by the receiver." => stated TcpProtoSpec.InWindowOk TcpProtoSpec.RecvOk

-- partial: InWindowOk honors every window an <ACK> announced (rule 1); tracking the actual maximum window sequence number (rule 2, SHOULD) is not stated
#rfc_requirement "RFC 7323" "§2.4 s7"
  "2) When window scaling is in effect, the receiver SHOULD track the actual maximum window sequence number (which is likely to be greater than the window announced by the most recent <ACK>, if more than one segment has arrived since the application consumed any data in the receive buffer)." => missing

#rfc_requirement "RFC 7323" "§2.4 s9"
  "3) The initial transmission MUST be within the window announced by the most recent <ACK>." => stated TcpProtoSpec.DataWindowOk

-- partial: SendRules leaves TSecr unconstrained when ACK is clear; setting it to zero (SHOULD) is not stated
#rfc_requirement "RFC 7323" "§3.2 s10"
  "If the ACK bit is not set in the outgoing TCP header, the sender of that segment SHOULD set the TSecr field to zero." => stated TcpProtoSpec.TsOptionRecommendedOk

#rfc_requirement "RFC 7323" "§3.2 s11"
  "When the ACK bit is set in an outgoing segment, the sender MUST echo a recently received TSval sent by the remote TCP in the TSval field of a Timestamps option." => stated TcpProtoSpec.SendRules

#rfc_requirement "RFC 7323" "§3.2 s12"
  "The exact rules on which TSval MUST be echoed are given in Section 4.3." => stated TcpProtoSpec.SendRules

#rfc_requirement "RFC 7323" "§3.2 s13"
  "When the ACK bit is not set, the receiver MUST ignore the value of the TSecr field." => stated TcpProtoSpec.RttmOk TcpProtoSpec.RttSamplesOk

#rfc_requirement "RFC 7323" "§3.2 s15"
  "Once TSopt has been successfully negotiated, that is both <SYN> and <SYN,ACK> contain TSopt, the TSopt MUST be sent in every non-<RST> segment for the duration of the connection, and SHOULD be sent in an <RST> segment (see Section 5.2 for details)." => stated TcpProtoSpec.SendRules TcpProtoSpec.TsOptionRecommendedOk

#rfc_requirement "RFC 7323" "§3.2 s16"
  "The TCP SHOULD remember this state by setting a flag, referred to as Snd.TS.OK, to one." => stated TcpProtoSpec.tsOkNow

-- partial: RecvOk and missingTs permit the silent drop (PawsVerdict.dropMissingTs); no rule requires it (SHOULD)
#rfc_requirement "RFC 7323" "§3.2 s17"
  "If a non-<RST> segment is received without a TSopt, a TCP SHOULD silently drop the segment." => stated TcpProtoSpec.MissingTsDropOk TcpProtoSpec.ActionOk

#rfc_requirement "RFC 7323" "§3.2 s18"
  "A TCP MUST NOT abort a TCP connection because any segment lacks an expected TSopt." => stated TcpProtoSpec.RecvOk TcpProtoSpec.ActionOk

#rfc_requirement "RFC 7323" "§3.2 s25"
  "If a TSopt is received on a connection where TSopt was not negotiated in the initial three-way handshake, the TSopt MUST be ignored and the packet processed normally." => stated TcpProtoSpec.PawsTsInput TcpProtoSpec.RttmOk TcpProtoSpec.RttSamplesOk

#rfc_requirement "RFC 7323" "§4.1 s3"
  "Values of this clock MUST be at least approximately proportional to real time, in order to measure actual RTT." => stated TcpProtoSpec.TsClockProportional TcpProtoSpec.TsClockOk

#rfc_requirement "RFC 7323" "§4.2 s6"
  "When multiple RTTMs per RTT are available to update the RTT estimator, an implementation SHOULD try to adhere to the spirit of the history specified in [RFC6298]." => missing

#rfc_requirement "RFC 7323" "§4.3 s7"
  "Thus, when delayed ACKs are in use, the receiver SHOULD reply with the TSval field from the earliest unacknowledged segment." => stated TcpProtoSpec.SendRules

#rfc_requirement "RFC 7323" "§4.3 s12"
  "An <ACK> for an out-of-order segment SHOULD, therefore, contain the timestamp from the most recent segment that advanced RCV.NXT." => stated TcpProtoSpec.SendRules

#rfc_requirement "RFC 7323" "§4.3 s17"
  "Thus, the timestamp from the latest segment (which filled the hole) MUST be echoed." => stated TcpProtoSpec.SendRules

#rfc_requirement "RFC 7323" "§5.2 s6"
  "The choice of incoming timestamps to be saved for this comparison MUST guarantee a value that is monotonically non-decreasing." => stated TcpProtoSpec.pawsRecords TcpProtoSpec.RecvOk

#rfc_requirement "RFC 7323" "§5.2 s20"
  "While still under discussion, to enable research into this area it is now RECOMMENDED that when generating an <RST>, if the segment causing the <RST> to be generated contains a Timestamps option, the <RST> should also contain a Timestamps option." => stated TcpProtoSpec.TsOptionRecommendedOk

#rfc_requirement "RFC 7323" "§5.2 s21"
  "In the <RST> segment, SEG.TSecr SHOULD be set to SEG.TSval from the incoming segment and SEG.TSval SHOULD be set to zero." => stated TcpProtoSpec.TsOptionRecommendedOk

#rfc_requirement "RFC 7323" "§5.2 s22"
  "If an <RST> is being generated because of a user abort, and Snd.TS.OK is set, then a Timestamps option SHOULD be included in the <RST>." => stated TcpProtoSpec.TsOptionRecommendedOk

#rfc_requirement "RFC 7323" "§5.2 s23"
  "When an <RST> segment is received, it MUST NOT be subjected to the PAWS check by verifying an acceptable value in SEG.TSval, and information from the Timestamps option MUST NOT be used to update connection state information." => stated TcpProtoSpec.RecvOk TcpProtoSpec.RttmOk TcpProtoSpec.SendRules

#rfc_requirement "RFC 7323" "§5.3 s1"
  "If the PAWS algorithm is used, the following processing MUST be performed on all incoming segments for a synchronized connection." => stated TcpProtoSpec.RecvOk TcpProtoSpec.ActionOk

#rfc_requirement "RFC 7323" "§5.3 s2"
  "Also, PAWS processing MUST take precedence over the regular TCP acceptability check (Section 3.3 in [RFC0793]), which is performed after verification of the received Timestamps option:" => stated TcpProtoSpec.RecvOk TcpProtoSpec.ActionOk

#rfc_requirement "RFC 7323" "§5.3 s12"
  "It is important to note that the timestamp MUST be checked only when a segment first arrives at the receiver, regardless of whether it is in sequence or it must be queued for later delivery." => stated TcpProtoSpec.RecvOk

#rfc_requirement "RFC 7323" "§5.4 s7"
  "It MUST tick at least once for each 2^31 bytes sent." => stated TcpProtoSpec.TsClockOk

-- partial: TsClockOk states at least one tick per second and per 2^31 bytes; at least one tick per window's worth of data (SHOULD) is not stated
#rfc_requirement "RFC 7323" "§5.4 s8"
  "In fact, in order to be useful to the sender for round-trip timing, the clock SHOULD tick at least once per window's worth of data, and even with the window extension defined in Section 2.2, 2^31 bytes must be at least two windows." => missing

#rfc_requirement "RFC 7323" "§5.4 s12"
  "The recycling time of the timestamp clock MUST be greater than MSL seconds." => stated TcpProtoSpec.TsClockOk

-- partial: PathMtuSendOk states DF set and sending within the reported path MTU when PAWS is used; that Path MTU Discovery itself (RFC 1191/1981/4821 processing) is implemented is not required by any rule tied to PAWS
#rfc_requirement "RFC 7323" "§5.7 s4"
  "Setting the DF bit implies the use of Path MTU Discovery as described in [RFC1191], [RFC1981], and [RFC4821]; thus, any TCP implementation that implements PAWS MUST also implement Path MTU Discovery." => missing

-- partial: TsClock has a per-connection offset; that it is random (RECOMMENDED) is not stated
#rfc_requirement "RFC 7323" "§7 s8"
  "It is therefore RECOMMENDED to generate a random, per-connection offset to be used with the clock source when generating the Timestamps option value (see Section 5.4)." => missing

-- partial: TsClock has a per-connection offset; that it is random (RECOMMENDED) is not stated
#rfc_requirement "RFC 7323" "§7.1 s3"
  "It is therefore RECOMMENDED to generate a random, per- connection offset to be used with the clock source when generating the Timestamps option value (see Section 5.4)." => missing

#rfc_requirements "RFC 7323"
