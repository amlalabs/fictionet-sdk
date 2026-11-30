import RfcRequirements.Command
import Sockets.Spec.Core
import TcpProtoSpec
import TcpProtoSpec.Endpoint

/-! # RFC 9293

TCP: every requirement ID of Appendix B (MUST-n, SHLD-n, MAY-n).

Each row: the requirement's ID and its text, as `#rfc_document` finds them
in `rfc/texts/rfc9293.txt`, then the rfc/ rules that state it, `missing`, or
`not_applicable` with the RFC's reason (see `RfcRequirements/Command.lean`).
-/

#rfc_document "RFC 9293" "rfc9293.txt" "tagged"

#rfc_requirement "RFC 9293" "MUST-1"
  "The window size MUST be treated as an unsigned number, or else large window sizes will appear like negative windows and TCP will not work (MUST-1)." => stated TcpProtoSpec.DataWindowOk

#rfc_requirement "RFC 9293" "MUST-2"
  "The sender MUST generate it (MUST-2) and the receiver MUST check it (MUST-3)." => stated TcpProtoSpec.Encodes TcpProtoSpec.SendOk

#rfc_requirement "RFC 9293" "MUST-3"
  "The sender MUST generate it (MUST-2) and the receiver MUST check it (MUST-3)." => stated TcpProtoSpec.Received

#rfc_requirement "RFC 9293" "MUST-69"
  "The content of the header beyond the End of Option List Option MUST be header padding of zeros (MUST-69)." => stated TcpProtoSpec.Encodes

#rfc_requirement "RFC 9293" "MUST-4"
  "A given TCP implementation can support any currently defined options, but the following options MUST be supported (MUST-4 -- note Maximum Segment Size Option support is also part of MUST-14 in Section 3.7.1):" => stated TcpProtoSpec.OptionsTolerated TcpProtoSpec.Received TcpProtoSpec.SendMss

-- receiving: parseOptions and SendMss read a received MSS option; sending: SendRules permits and bounds it, and MssOfferedOk (SHLD-5) asks for it on every SYN when the receive MSS is not the default
#rfc_requirement "RFC 9293" "MUST-14"
  "A given TCP implementation can support any currently defined options, but the following options MUST be supported (MUST-4 -- note Maximum Segment Size Option support is also part of MUST-14 in Section 3.7.1):" => stated TcpProtoSpec.SendMss TcpProtoSpec.SendRules TcpProtoSpec.MssOfferedOk

#rfc_requirement "RFC 9293" "MUST-5"
  "A TCP implementation MUST be able to receive a TCP Option in any segment (MUST-5)." => stated TcpProtoSpec.Received

#rfc_requirement "RFC 9293" "MUST-6"
  "A TCP implementation MUST (MUST-6) ignore without error any TCP Option it does not implement, assuming that the option has a length field." => stated TcpProtoSpec.Received TcpProtoSpec.OptionsTolerated

#rfc_requirement "RFC 9293" "MUST-68"
  "All TCP Options except End of Option List Option (EOL) and No-Operation (NOP) MUST have length fields, including all future options (MUST-68)." => stated TcpProtoSpec.Encodes TcpProtoSpec.OptionsTolerated

#rfc_requirement "RFC 9293" "MUST-7"
  "TCP implementations MUST be prepared to handle an illegal option length (e.g., zero); a suggested procedure is to reset the connection and log the error cause (MUST-7)." => stated TcpProtoSpec.Received TcpProtoSpec.OptionsTolerated

#rfc_requirement "RFC 9293" "MUST-64"
  "There is no guarantee that senders will use this option, so receivers MUST be prepared to process options even if they do not begin on a word boundary (MUST-64)." => stated TcpProtoSpec.OptionsTolerated

#rfc_requirement "RFC 9293" "MUST-66"
  "A TCP receiver MUST process the RST and URG fields of all incoming segments, even when the receive window is zero (MUST-66)." => stated TcpProtoSpec.ActionOk TcpProtoSpec.SyncedActionOk TcpProtoSpec.UrgentReportOk

-- Reading (owner's ruling, 2026-11-26, board msg503): the ISS of every first SYN of a connection not reopened from TIME-WAIT is M(t) + F(conn) (IsnClockDrivenOk, in EndpointTrace); a reopened connection keeps MAY-2 (ReopenIsnOk).
#rfc_requirement "RFC 9293" "MUST-8"
  "A TCP implementation MUST use the above type of \"clock\" for clock- driven selection of initial sequence numbers (MUST-8), and SHOULD generate its initial sequence numbers with the expression:" => stated TcpProtoSpec.IsnClockOk TcpProtoSpec.IsnClockDrivenOk

-- F() is LocalConfig.isnOffset. IsnKeyedOk (in ValidTrace) states that it differs between secrets and between connections and that the timer M does not depend on the secret; IsnPrfOk, the named assumption a claim takes as a hypothesis, states that F() on one connection does not determine it on another (the cryptographic part of "not computable from the outside").
#rfc_requirement "RFC 9293" "MUST-9"
  "F() MUST NOT be computable from the outside (MUST-9), or an attacker could still guess at sequence numbers from the ISN used for some other connection." => stated TcpProtoSpec.IsnKeyedOk TcpProtoSpec.IsnPrfOk

#rfc_requirement "RFC 9293" "MUST-11"
  "Note that a TCP implementation MUST keep track of whether a connection has reached SYN-RECEIVED state as the result of a passive OPEN or an active OPEN (MUST-11)." => stated TcpProtoSpec.passiveOpen TcpProtoSpec.SyncedActionOk

#rfc_requirement "RFC 9293" "MUST-12"
  "If the local TCP connection is closed by the remote side due to a FIN or RST received from the remote side, then the local application MUST be informed whether it closed normally or was aborted (MUST-12)." => stated TcpProtoSpec.CloseReportOk

#rfc_requirement "RFC 9293" "MUST-13"
  "When a connection is closed actively, it MUST linger in the TIME-WAIT state for a time 2xMSL (Maximum Segment Lifetime) (MUST-13)." => stated TcpProtoSpec.CloseOk

#rfc_requirement "RFC 9293" "MUST-15"
  "If an MSS Option is not received at connection setup, TCP implementations MUST assume a default send MSS of 536 (576 - 40) for IPv4 or 1220 (1280 - 60) for IPv6 (MUST-15)." => stated TcpProtoSpec.SendMss TcpProtoSpec.AgreedOk

-- MMS_S is the IP layer's (mmsSFor: pathLimit, or an authorized probe size), never the segment's (cold audit row 1).
#rfc_requirement "RFC 9293" "MUST-16"
  "The maximum size of a segment that a TCP endpoint really sends, the \"effective send MSS\", MUST be the smaller (MUST-16) of the send MSS (that reflects the available reassembly buffer size at the remote host, the EMTU_R [19]) and the largest transmission size permitted by the IP layer (EMTU_S [19]):" => stated TcpProtoSpec.SegmentSizeOk TcpProtoSpec.SendOk

#rfc_requirement "RFC 9293" "MUST-67"
  "where MMS_R is the maximum size for a transport-layer message that can be received (and reassembled at the IP layer) (MUST-67)." => stated TcpProtoSpec.SendRules

#rfc_requirement "RFC 9293" "MUST-17"
  "However, there MUST be a way for an application to disable the Nagle algorithm on an individual connection (MUST-17)." => stated TcpProtoSpec.nagleOn TcpProtoSpec.SenderSwsOk

#rfc_requirement "RFC 9293" "MUST-18"
  "The RTO MUST be computed according to the algorithm in [10], including Karn's algorithm for taking RTT samples (MUST-18)." => stated TcpProtoSpec.RttSamplesOk TcpProtoSpec.RttPerRttOk TcpProtoSpec.RetransmitTimingOk TcpProtoSpec.EndpointConfig.Valid

#rfc_requirement "RFC 9293" "MUST-19"
  "A TCP endpoint MUST implement the basic congestion control algorithms slow start, congestion avoidance, and exponential backoff of RTO to avoid creating congestion collapse conditions (MUST-19)." => stated TcpProtoSpec.CongestionRecordsOk TcpProtoSpec.CaPerRttOk TcpProtoSpec.CwndBoundOk TcpProtoSpec.RetransmitTimingOk

#rfc_requirement "RFC 9293" "MUST-20"
  "The following procedure MUST be used to handle excessive retransmissions of data segments (MUST-20):" => stated TcpProtoSpec.R1Ok TcpProtoSpec.R2Ok TcpProtoSpec.EndpointConfig.Valid

#rfc_requirement "RFC 9293" "MUST-21"
  "(d) An application MUST (MUST-21) be able to set the value for R2 for a particular connection." => stated TcpProtoSpec.R2Ok

#rfc_requirement "RFC 9293" "MUST-23"
  "In particular, R2 for a SYN segment MUST be set large enough to provide retransmission of the segment for at least 3 minutes (MUST-23)." => stated TcpProtoSpec.EndpointConfig.Valid TcpProtoSpec.TimeoutCloseOk

#rfc_requirement "RFC 9293" "MUST-24"
  "If keep-alives are included, the application MUST be able to turn them on or off for each TCP connection (MUST-24), and they MUST default to off (MUST-25)." => stated TcpProtoSpec.KeepAliveOk

#rfc_requirement "RFC 9293" "MUST-25"
  "If keep-alives are included, the application MUST be able to turn them on or off for each TCP connection (MUST-24), and they MUST default to off (MUST-25)." => stated TcpProtoSpec.KeepAliveOk

-- Accepted data and acknowledgments reset the idle interval.
-- An arrival answered without processing does not reset it.
#rfc_requirement "RFC 9293" "MUST-26"
  "Keep-alive packets MUST only be sent when no sent data is outstanding, and no data or acknowledgment packets have been received for the connection within an interval (MUST-26)." => stated TcpProtoSpec.KeepAliveOk TcpProtoSpec.keepAliveForm

#rfc_requirement "RFC 9293" "MUST-27"
  "This interval MUST be configurable (MUST-27) and MUST default to no less than two hours (MUST-28)." => stated TcpProtoSpec.KeepAliveOk

#rfc_requirement "RFC 9293" "MUST-28"
  "This interval MUST be configurable (MUST-27) and MUST default to no less than two hours (MUST-28)." => stated TcpProtoSpec.EndpointConfig.Valid TcpProtoSpec.KeepAliveOk

#rfc_requirement "RFC 9293" "MUST-29"
  "Consequently, if a keep-alive mechanism is implemented it MUST NOT interpret failure to respond to any specific probe as a dead connection (MUST-29)." => stated TcpProtoSpec.TimeoutCloseOk

#rfc_requirement "RFC 9293" "MUST-30"
  "However, TCP implementations MUST still include support for the urgent mechanism (MUST-30)." => stated TcpProtoSpec.SendRules TcpProtoSpec.SendUrgentOk TcpProtoSpec.UrgentReportOk

#rfc_requirement "RFC 9293" "MUST-31"
  "A TCP implementation MUST support a sequence of urgent data of any length (MUST-31) [19]." => stated TcpProtoSpec.SendUrgentOk TcpProtoSpec.SendRules TcpProtoSpec.UrgentReportOk

#rfc_requirement "RFC 9293" "MUST-62"
  "The urgent pointer MUST point to the sequence number of the octet following the urgent data (MUST-62)." => stated TcpProtoSpec.SendRules TcpProtoSpec.SendUrgentOk

#rfc_requirement "RFC 9293" "MUST-32"
  "A TCP implementation MUST (MUST-32) inform the application layer asynchronously whenever it receives an urgent pointer and there was previously no pending urgent data, or whenever the urgent pointer advances in the data stream." => stated TcpProtoSpec.UrgentReportOk

#rfc_requirement "RFC 9293" "MUST-33"
  "The TCP implementation MUST (MUST-33) provide a way for the application to learn how much urgent data remains to be read from the connection, or at least to determine whether more urgent data remains to be read [19]." => stated TcpProtoSpec.UrgentReportOk

#rfc_requirement "RFC 9293" "MUST-34"
  "However, a sending TCP peer MUST be robust against window shrinking, which may cause the \"usable window\" (see Section 3.8.6.2.1) to become negative (MUST-34)." => stated TcpProtoSpec.DataWindowOk

#rfc_requirement "RFC 9293" "MUST-35"
  "If the window shrinks to zero, the TCP implementation MUST probe it in the standard way (described below) (MUST-35)." => stated TcpProtoSpec.ZeroWindowProbed TcpProtoSpec.DataWindowOk

#rfc_requirement "RFC 9293" "MUST-36"
  "Probing of zero (offered) windows MUST be supported (MUST-36)." => stated TcpProtoSpec.ZeroWindowProbed TcpProtoSpec.DataWindowOk

#rfc_requirement "RFC 9293" "MUST-37"
  "As long as the receiving TCP peer continues to send acknowledgments in response to the probe segments, the sending TCP peer MUST allow the connection to stay open (MUST-37)." => stated TcpProtoSpec.TimeoutCloseOk TcpProtoSpec.R2Ok

-- EndpointConfig.Valid bounds the override timeout to 100..1000 ms (owner's ruling, board msg503: "The override timeout should be in the range 0.1 - 1.0 seconds" binds MUST-38).
-- SenderSwsOk reads Eff.snd.MSS from the connection (effSndMssNow: SendMSS, MMS_S from the IP layer's pathLimit, the segment's own headers), never from the segment (cold audit row 1).
#rfc_requirement "RFC 9293" "MUST-38"
  "A TCP implementation MUST include a SWS avoidance algorithm in the sender (MUST-38)." => stated TcpProtoSpec.SenderSwsOk

-- ReceiverSwsOk reads RCV.BUFF from LocalConfig.rcvBuff and RCV.USER from the log (rcvUserNow: octets RCV.NXT advanced over less those RECEIVE returned), never from the segment (cold audit row 2).
#rfc_requirement "RFC 9293" "MUST-39"
  "A TCP implementation MUST include a SWS avoidance algorithm in the receiver (MUST-39)." => stated TcpProtoSpec.ReceiverSwsOk

#rfc_requirement "RFC 9293" "MUST-40"
  "A TCP endpoint SHOULD implement a delayed ACK (SHLD-18), but an ACK should not be excessively delayed; in particular, the delay MUST be less than 0.5 seconds (MUST-40)." => stated TcpProtoSpec.AckDeadlinesOk

#rfc_requirement "RFC 9293" "MUST-41"
  "Every passive OPEN call either creates a new connection record in LISTEN state, or it returns an error; it MUST NOT affect any previously created connection record (MUST-41)." => stated TcpProtoSpec.HostOpenOk Sockets.Step.bindOk Sockets.Step.listenOk

#rfc_requirement "RFC 9293" "MUST-42"
  "A TCP implementation that supports multiple concurrent connections MUST provide an OPEN call that will functionally allow an application to LISTEN on a port while a connection block with the same local port is in SYN-SENT or SYN-RECEIVED state (MUST-42)." => stated TcpProtoSpec.HostOpenOk

#rfc_requirement "RFC 9293" "MUST-43"
  "The optional \"local IP address\" parameter MUST be supported to allow the specification of the local IP address (MUST-43)." => stated TcpProtoSpec.OpenOk

#rfc_requirement "RFC 9293" "MUST-44"
  "If an application on a multihomed host does not specify the local IP address when actively opening a TCP connection, then the TCP implementation MUST ask the IP layer to select a local IP address before sending the (first) SYN (MUST-44)." => stated TcpProtoSpec.OpenOk

#rfc_requirement "RFC 9293" "MUST-46"
  "A TCP implementation MUST reject as an error a local OPEN call for an invalid remote IP address (e.g., a broadcast or multicast address) (MUST-46)." => stated TcpProtoSpec.OpenOk TcpProtoSpec.RefusedOk

#rfc_requirement "RFC 9293" "MUST-60"
  "If PUSH flags are not implemented, then the sending TCP peer: (1) MUST NOT buffer data indefinitely (MUST-60), and (2) MUST set the PSH bit in the last buffered segment (i.e., when there is no more queued data to be sent) (MUST-61)." => stated TcpProtoSpec.NoIndefiniteBuffering

#rfc_requirement "RFC 9293" "MUST-61"
  "If PUSH flags are not implemented, then the sending TCP peer: (1) MUST NOT buffer data indefinitely (MUST-60), and (2) MUST set the PSH bit in the last buffered segment (i.e., when there is no more queued data to be sent) (MUST-61)." => stated TcpProtoSpec.PushOk

#rfc_requirement "RFC 9293" "MUST-47"
  "There MUST be a mechanism for reporting soft TCP error conditions to the application (MUST-47)." => stated TcpProtoSpec.IcmpOk TcpProtoSpec.R1Ok TcpProtoSpec.UrgentReportOk

#rfc_requirement "RFC 9293" "MUST-48"
  "The application layer MUST be able to specify the Differentiated Services field for segments that are sent on a connection (MUST-48)." => stated TcpProtoSpec.IpFieldsRecommendedOk

#rfc_requirement "RFC 9293" "MUST-49"
  "Time to Live (TTL): The TTL value used to send TCP segments MUST be configurable (MUST-49)." => stated TcpProtoSpec.IpFieldsOk

#rfc_requirement "RFC 9293" "MUST-51"
  "An application MUST be able to specify a source route when it actively opens a TCP connection (MUST-51), and this MUST take precedence over a source route received in a datagram (MUST-52)." => stated TcpProtoSpec.IpFieldsOk

#rfc_requirement "RFC 9293" "MUST-52"
  "An application MUST be able to specify a source route when it actively opens a TCP connection (MUST-51), and this MUST take precedence over a source route received in a datagram (MUST-52)." => stated TcpProtoSpec.IpFieldsOk

#rfc_requirement "RFC 9293" "MUST-53"
  "When a TCP connection is OPENed passively and a packet arrives with a completed IP Source Route Option (containing a return route), TCP implementations MUST save the return route and use it for all segments sent on this connection (MUST-53)." => stated TcpProtoSpec.IpFieldsOk

-- partial: TcpProtoSpec.IcmpOk states how an ICMP error in a connection's log is acted on (soft errors reported, Source Quench discarded, no abort on soft errors); directing the error to the connection that created it is stated in the host reading, outside rfc/ (core/verification/rfc-form: HostForm.EvOk sends a delivered error to the TCB of the quoted 4-tuple, HostCalls.UnmatchedIcmpOk lets the host set an error aside only when no TCB holds that 4-tuple)
#rfc_requirement "RFC 9293" "MUST-54"
  "TCP implementations MUST act on an ICMP error message passed up from the IP layer, directing it to the connection that created the error (MUST-54)." => missing

#rfc_requirement "RFC 9293" "MUST-55"
  "Source Quench TCP implementations MUST silently discard any received ICMP Source Quench messages (MUST-55)." => stated TcpProtoSpec.IcmpOk TcpProtoSpec.CongestionStepOk TcpProtoSpec.AbortCloseOk

#rfc_requirement "RFC 9293" "MUST-56"
  "Since these Unreachable messages indicate soft error conditions, a TCP implementation MUST NOT abort the connection (MUST-56), and it SHOULD make the information available to the application (SHLD-25)." => stated TcpProtoSpec.IcmpOk TcpProtoSpec.AbortCloseOk

-- partial: TcpProtoSpec.SendRules (through owedReplies) lets one ACK discharge every owed ACK; no rule requires ACK segments to be aggregated whenever possible
#rfc_requirement "RFC 9293" "MUST-58"
  "o In general, the processing of received segments MUST be implemented to aggregate ACK segments whenever possible (MUST-58)." => missing

-- partial: TcpProtoSpec.SendRules (through owedReplies) lets one ACK answer several arrivals; no rule requires a series of queued segments to be processed before any ACK is sent
#rfc_requirement "RFC 9293" "MUST-59"
  "For example, if the TCP endpoint is processing a series of queued segments, it MUST process them all before sending any ACK segments (MUST-59)." => missing

#rfc_requirement "RFC 9293" "MUST-65"
  "MSS not sent on non-SYN segments" => stated TcpProtoSpec.SendRules

#rfc_requirement "RFC 9293" "MUST-10"
  "Support simultaneous open attempts" => stated TcpProtoSpec.ActionOk TcpProtoSpec.SendRules

#rfc_requirement "RFC 9293" "MUST-45"
  "* Otherwise, use local addr of connection" => stated TcpProtoSpec.LocalAddressOk

#rfc_requirement "RFC 9293" "MUST-57"
  "Silently discard seg to bcast/mcast addr" => stated TcpProtoSpec.discardsSyn TcpProtoSpec.RecvOk TcpProtoSpec.ClosedOk TcpProtoSpec.ListenOk

#rfc_requirement "RFC 9293" "MUST-22"
  "Same mechanism for SYNs" => stated TcpProtoSpec.R1Ok TcpProtoSpec.R2Ok TcpProtoSpec.TimeoutCloseOk

#rfc_requirement "RFC 9293" "MUST-50"
  "Ignore options TCP doesn't understand" => stated TcpProtoSpec.IpOptionsIgnored TcpProtoSpec.ReturnRouteFromOptionOk

#rfc_requirement "RFC 9293" "MUST-63"
  "Reject SYN from invalid IP address" => stated TcpProtoSpec.discardsSyn TcpProtoSpec.RecvOk TcpProtoSpec.ClosedOk TcpProtoSpec.ListenOk

-- partial: SendOk and IsnKeyedOk state ISN = M + F(addresses, ports) with F() depending on the secret; that F() is a pseudorandom function is not stated
#rfc_requirement "RFC 9293" "SHLD-1"
  "where M is the 4 microsecond timer, and F() is a pseudorandom function (PRF) of the connection's identifying parameters (\"localip, localport, remoteip, remoteport\") and a secret key (\"secretkey\") (SHLD-1)." => missing

#rfc_requirement "RFC 9293" "SHLD-2"
  "TCP implementations SHOULD allow a received RST segment to include data (SHLD-2)." => stated TcpProtoSpec.ActionOk TcpProtoSpec.SyncedActionOk

-- MAY: optional
#rfc_requirement "RFC 9293" "MAY-1"
  "A host MAY implement a \"half-duplex\" TCP close sequence, so that an application that has called CLOSE cannot continue to read data from the connection (MAY-1)." => missing

-- partial: AbortCloseOk permits an abort after a CLOSE that leaves received data unread; it does not require the RST, nor for data received after CLOSE
#rfc_requirement "RFC 9293" "SHLD-3"
  "If such a host issues a CLOSE call while received data is still pending in the TCP connection, or if new data is received after CLOSE is called, its TCP implementation SHOULD send a RST to show that data was lost (SHLD-3)." => missing

#rfc_requirement "RFC 9293" "MAY-2"
  "However, it MAY accept a new SYN from the remote TCP endpoint to reopen the connection directly from TIME-WAIT state (MAY-2), if it:" => stated TcpProtoSpec.ReopenOk TcpProtoSpec.ReopenIsnOk TcpProtoSpec.ActionOk

#rfc_requirement "RFC 9293" "SHLD-4"
  "This algorithm for reducing TIME-WAIT is a Best Current Practice that SHOULD be implemented since Timestamp Options are commonly used, and using them to reduce TIME-WAIT provides benefits for busy Internet servers (SHLD-4)." => stated TcpProtoSpec.TimeWaitReuseOk

#rfc_requirement "RFC 9293" "SHLD-5"
  "TCP implementations SHOULD send an MSS Option in every SYN segment when its receive MSS differs from the default 536 for IPv4 or 1220 for IPv6 (SHLD-5), and MAY send it always (MAY-3)." => stated TcpProtoSpec.MssOfferedOk

#rfc_requirement "RFC 9293" "MAY-3"
  "TCP implementations SHOULD send an MSS Option in every SYN segment when its receive MSS differs from the default 536 for IPv4 or 1220 for IPv6 (SHLD-5), and MAY send it always (MAY-3)." => stated TcpProtoSpec.SendRules

#rfc_requirement "RFC 9293" "SHLD-6"
  "As a result, when the effective MTU of an interface varies packet-to- packet, TCP implementations SHOULD use the smallest effective MTU of the interface to calculate the value to advertise in the MSS Option (SHLD-6)." => stated TcpProtoSpec.MssFromSmallestMtuOk

#rfc_requirement "RFC 9293" "SHLD-7"
  "A TCP implementation SHOULD implement the Nagle algorithm to coalesce short segments (SHLD-7)." => stated TcpProtoSpec.SenderSwsOk

-- MAY: optional
#rfc_requirement "RFC 9293" "MAY-4"
  "RFC 1122 allows that if a retransmitted packet is identical to the original packet (which implies not only that the data boundaries have not changed, but also that none of the headers have changed), then the same IPv4 Identification field MAY be used (see Section 3.2.1.5 of RFC 1122) (MAY-4)." => missing

-- MAY: optional
#rfc_requirement "RFC 9293" "MAY-18"
  "An endpoint MAY implement such alternative algorithms provided that the algorithms are conformant with the TCP specifications from the IETF Standards Track as described in RFC 2914, RFC 5033 [7], and RFC 8961 [15] (MAY-18)." => missing

#rfc_requirement "RFC 9293" "SHLD-9"
  "(e) TCP implementations SHOULD inform the application of the delivery problem (unless such information has been disabled by the application; see the \"Asynchronous Reports\" section (Section 3.9.1.8)), when R1 is reached and before R2 (SHLD-9)." => stated TcpProtoSpec.R1Ok TcpProtoSpec.DeliveryReportOk

-- partial: EndpointConfig.Recommended requires a count R1 of at least 4 transmissions; an R1 measured in time is not bounded below by 3 retransmissions at the current RTO
#rfc_requirement "RFC 9293" "SHLD-10"
  "The value of R1 SHOULD correspond to at least 3 retransmissions, at the current RTO (SHLD-10)." => missing

#rfc_requirement "RFC 9293" "SHLD-11"
  "The value of R2 SHOULD correspond to at least 100 seconds (SHLD-11)." => stated TcpProtoSpec.R2LongOk

#rfc_requirement "RFC 9293" "MAY-5"
  "Implementers MAY include \"keep-alives\" in their TCP implementations (MAY-5), although this practice is not universally accepted." => stated TcpProtoSpec.KeepAliveOk TcpProtoSpec.keepAliveForm

#rfc_requirement "RFC 9293" "SHLD-12"
  "An implementation SHOULD send a keep-alive segment with no data (SHLD-12); however, it MAY be configurable to send a keep-alive segment containing one garbage octet (MAY-6), for compatibility with erroneous TCP implementations." => stated TcpProtoSpec.KeepAliveEmptyOk

#rfc_requirement "RFC 9293" "MAY-6"
  "An implementation SHOULD send a keep-alive segment with no data (SHLD-12); however, it MAY be configurable to send a keep-alive segment containing one garbage octet (MAY-6), for compatibility with erroneous TCP implementations." => stated TcpProtoSpec.KeepAliveEmptyOk TcpProtoSpec.keepAliveForm

#rfc_requirement "RFC 9293" "SHLD-14"
  "A TCP receiver SHOULD NOT shrink the window, i.e., move the right window edge to the left (SHLD-14)." => stated TcpProtoSpec.WindowKeptOk

#rfc_requirement "RFC 9293" "SHLD-15"
  "If this happens, the sender SHOULD NOT send new data (SHLD-15), but SHOULD retransmit normally the old unacknowledged data between SND.UNA and SND.UNA+SND.WND (SHLD-16)." => stated TcpProtoSpec.DataWindowOk

#rfc_requirement "RFC 9293" "SHLD-16"
  "If this happens, the sender SHOULD NOT send new data (SHLD-15), but SHOULD retransmit normally the old unacknowledged data between SND.UNA and SND.UNA+SND.WND (SHLD-16)." => stated TcpProtoSpec.RetransmittedOnExpiry TcpProtoSpec.RetransmittedInRun TcpProtoSpec.DataWindowOk

#rfc_requirement "RFC 9293" "MAY-7"
  "The sender MAY also retransmit old data beyond SND.UNA+SND.WND (MAY-7), but SHOULD NOT time out the connection if data beyond the right window edge is not acknowledged (SHLD-17)." => stated TcpProtoSpec.DataWindowOk

-- TimeoutCloseOk allows a timeout close only for SND.UNA (R2, the user timeout) or keep-alives, and never while probes are answered; SND.UNA is inside the window whenever SND.WND > 0, so unacknowledged data beyond the right edge never closes the connection
#rfc_requirement "RFC 9293" "SHLD-17"
  "The sender MAY also retransmit old data beyond SND.UNA+SND.WND (MAY-7), but SHOULD NOT time out the connection if data beyond the right window edge is not acknowledged (SHLD-17)." => stated TcpProtoSpec.TimeoutCloseOk TcpProtoSpec.R2Ok

-- MAY: optional
#rfc_requirement "RFC 9293" "MAY-8"
  "A TCP implementation MAY keep its offered receive window closed indefinitely (MAY-8)." => missing

#rfc_requirement "RFC 9293" "SHLD-30"
  "The transmitting host SHOULD send the first zero-window probe when a zero window has existed for the retransmission timeout period (SHLD- 29) (Section 3.8.1), and SHOULD increase exponentially the interval between successive probes (SHLD-30)." => stated TcpProtoSpec.ProbeTimingOk TcpProtoSpec.EndpointConfig.Recommended

-- partial: AckDeadlinesOk states the 0.5 s bound a delayed ACK must meet (MUST-40); that ACKs are delayed at all is not stated
#rfc_requirement "RFC 9293" "SHLD-18"
  "A TCP endpoint SHOULD implement a delayed ACK (SHLD-18), but an ACK should not be excessively delayed; in particular, the delay MUST be less than 0.5 seconds (MUST-40)." => missing

#rfc_requirement "RFC 9293" "SHLD-19"
  "An ACK SHOULD be generated for at least every second full-sized segment or 2*RMSS bytes of new data (where RMSS is the MSS specified by the TCP endpoint receiving the segments to be acknowledged, or the default value if not specified) (SHLD-19)." => stated TcpProtoSpec.AckPromptOk TcpProtoSpec.ackNow

-- partial: SEND carries a PUSH flag (EndpointConfig.pushFlags) and SenderSwsOk uses it; that the PSH bit is set in the last segment made from a pushed buffer is not stated
#rfc_requirement "RFC 9293" "MAY-15"
  "A TCP endpoint MAY implement PUSH flags on SEND calls (MAY-15)." => missing

#rfc_requirement "RFC 9293" "SHLD-27"
  "The transmitter SHOULD collapse successive bits when it packetizes data, to send the largest possible segment (SHLD-27)." => missing

#rfc_requirement "RFC 9293" "MAY-16"
  "When an application issues a series of SEND calls without setting the PUSH flag, the TCP implementation MAY aggregate the data internally without sending it (MAY-16)." => stated TcpProtoSpec.SenderSwsOk

#rfc_requirement "RFC 9293" "SHLD-28"
  "However, a TCP implementation SHOULD send a maximum-sized segment whenever possible (SHLD-28) to improve performance (see Section 3.8.6.2.1)." => missing

#rfc_requirement "RFC 9293" "SHLD-13"
  "New applications SHOULD NOT set the URGENT flag [39] due to implementation differences and middlebox issues (SHLD-13)." => not_applicable "RFC 9293 §3.9.1.2: \"New applications SHOULD NOT set the URGENT flag\"; a requirement on the application, not on the TCP implementation"

-- MAY: optional
#rfc_requirement "RFC 9293" "MAY-17"
  "A TCP receiver MAY pass a received PSH bit to the application layer via the PUSH flag in the interface (MAY-17), but it is not required (this was clarified in RFC 1122, Section 4.2.2.2)." => missing

-- MAY: optional
#rfc_requirement "RFC 9293" "MAY-14"
  "The FLUSH call MAY be implemented (MAY-14)." => missing

#rfc_requirement "RFC 9293" "SHLD-20"
  "However, an application program that does not want to receive such ERROR_REPORT calls SHOULD be able to effectively disable these calls (SHLD-20)." => stated TcpProtoSpec.ErrorReportsOffOk

#rfc_requirement "RFC 9293" "SHLD-21"
  "It is not required, but the application SHOULD be able to change the Differentiated Services field during the connection lifetime (SHLD-21)." => stated TcpProtoSpec.IpFieldsRecommendedOk

#rfc_requirement "RFC 9293" "SHLD-22"
  "TCP implementations SHOULD pass the current Differentiated Services field value without change to the IP layer, when it sends segments on the connection (SHLD-22)." => stated TcpProtoSpec.IpFieldsRecommendedOk

-- MAY: optional
#rfc_requirement "RFC 9293" "MAY-9"
  "TCP implementations MAY pass the most recently received Differentiated Services field up to the application (MAY-9)." => missing

#rfc_requirement "RFC 9293" "SHLD-23"
  "Generally, an application SHOULD NOT change the Diffserv field value during the course of a connection (SHLD-23)." => not_applicable "RFC 9293 §3.9.2: \"Generally, an application SHOULD NOT change the Diffserv field value during the course of a connection\"; a requirement on the application, not on the TCP implementation"

-- MAY: optional
#rfc_requirement "RFC 9293" "MAY-10"
  "A TCP implementation MAY support the Timestamp (MAY-10) and Record Route (MAY-11) Options." => missing

-- MAY: optional
#rfc_requirement "RFC 9293" "MAY-11"
  "A TCP implementation MAY support the Timestamp (MAY-10) and Record Route (MAY-11) Options." => missing

#rfc_requirement "RFC 9293" "SHLD-24"
  "If a different source route arrives in a later segment, the later definition SHOULD override the earlier one (SHLD-24)." => stated TcpProtoSpec.IpFieldsRecommendedOk

#rfc_requirement "RFC 9293" "SHLD-25"
  "Since these Unreachable messages indicate soft error conditions, a TCP implementation MUST NOT abort the connection (MUST-56), and it SHOULD make the information available to the application (SHLD-25)." => stated TcpProtoSpec.IcmpRecommendedOk

#rfc_requirement "RFC 9293" "SHLD-26"
  "These are hard error conditions, so TCP implementations SHOULD abort the connection (SHLD-26). [35] notes that some implementations do not abort connections when an ICMP hard error is received for a connection that is in any of the synchronized states." => stated TcpProtoSpec.IcmpRecommendedOk

#rfc_requirement "RFC 9293" "SHLD-31"
  "Segments with higher beginning sequence numbers SHOULD be held for later processing (SHLD-31)." => stated TcpProtoSpec.RetainOutOfOrderOk TcpProtoSpec.RetainOutOfOrderSendOk

#rfc_requirement "RFC 9293" "MAY-12"
  "- if the ACK bit is off, drop the segment and return - if the ACK bit is on, o RFC 5961 [9], Section 5 describes a potential blind data injection attack, and mitigation that implementations MAY choose to include (MAY-12)." => stated TcpProtoSpec.SyncedActionOk

#rfc_requirement "RFC 9293" "MAY-13"
  "o A TCP implementation MAY send an ACK segment acknowledging RCV.NXT when a valid segment arrives that is in the window but not at the left window edge (MAY-13)." => stated TcpProtoSpec.AckPromptOk TcpProtoSpec.ackNow

#rfc_requirement "RFC 9293" "SHLD-29"
  "* First probe after RTO" => stated TcpProtoSpec.ProbeTimingOk

-- partial: SendRules, RecvOk and EctKeptOffOk state the RFC 3168 rules once ECN is negotiated; that this side implements ECN (offers ECN-setup) is not stated
#rfc_requirement "RFC 9293" "SHLD-8"
  "Support ECN" => missing

#rfc_requirements "RFC 9293"
