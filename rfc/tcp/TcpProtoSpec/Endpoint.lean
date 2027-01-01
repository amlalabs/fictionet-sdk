import TcpProtoSpec.Endpoint.Prefixes
import TcpProtoSpec.Endpoint.Log
import TcpProtoSpec.Endpoint.Configuration
import TcpProtoSpec.Endpoint.Settings
import TcpProtoSpec.Endpoint.SendSequence
import TcpProtoSpec.Endpoint.Rto
import TcpProtoSpec.Endpoint.LossDetection
import TcpProtoSpec.Endpoint.SackedSkip
import TcpProtoSpec.Endpoint.RetransmitTiming
import TcpProtoSpec.Endpoint.RttSampling
import TcpProtoSpec.Endpoint.TransmissionStalls
import TcpProtoSpec.Endpoint.RetryClocks
import TcpProtoSpec.Endpoint.RetryThresholds
import TcpProtoSpec.Endpoint.TimeoutClose
import TcpProtoSpec.Endpoint.TimerExpiry
import TcpProtoSpec.Endpoint.KeepAlive
import TcpProtoSpec.Endpoint.Congestion
import TcpProtoSpec.Endpoint.CongestionRecords
import TcpProtoSpec.Endpoint.RecoveryBounds
import TcpProtoSpec.Endpoint.Ecn
import TcpProtoSpec.Endpoint.ApplicationReports
import TcpProtoSpec.Endpoint.ReceiveAfterEnd
import TcpProtoSpec.Endpoint.ApplicationCalls
import TcpProtoSpec.Endpoint.ReceiveData
import TcpProtoSpec.Endpoint.AbortAndOpen
import TcpProtoSpec.Endpoint.IpInterface
import TcpProtoSpec.Endpoint.ContinuousRuns
import TcpProtoSpec.Endpoint.HostOpen
import TcpProtoSpec.Endpoint.Mandatory
import TcpProtoSpec.Endpoint.IsnShown
import TcpProtoSpec.Endpoint.Finished
import TcpProtoSpec.Endpoint.RecommendedTimers
import TcpProtoSpec.Endpoint.RecommendedSignals
import TcpProtoSpec.Endpoint.Recommended

/-!
# TCP endpoint rules: timers, congestion control, the application and IP interfaces

`TcpProtoSpec` states what goes on the wire, over one connection's log of
segments (`TcpProtoSpec.Event`). The RFC rules here also speak of what the
application asked for, what TCP told it, the retransmission timer, the RTT
measurements, the congestion window, the receive buffer and the IP fields of
each segment. They are stated over the endpoint log (`Entry`): the same
segments and events, with those observations between them. `proj` gives back
the protocol log, which must meet `TcpProtoSpec.ValidTrace`.

The MUST and MUST NOT rules are `EndpointTrace`; a complete log, with the
application's OPEN, CLOSE and ABORT carried out, is `EndpointFinished`. The SHOULD, SHOULD NOT and
RECOMMENDED rules (and the algorithms the RFCs give as "recommended" or
"suggested") are `EndpointRecommended`, which includes `EndpointTrace` and
`TcpProtoSpec.RecommendedTrace`.

Each rule quotes the RFC text it states.

A rule that asks for an entry made because of an event (an RTT sample, a
congestion record, a report, the deletion) asks for it in TCP's response to
that event, after it and before the next event (`Entry.input`,
`inResponse`; RFC 9293 §3.10), never at a fixed place: no RFC orders the
parts of one response. A congestion record answers the last entry before
it that is not one TCP makes beside its records (an RTT sample, another
congestion record, a restart after idle, a report or a cwnd reduction:
`Entry.isReaction`). A segment sent is not one of those, so a record right
after it answers the segment (`lastTrigger`).

| RFC section | Requirement | Definition |
| --- | --- | --- |
| 6298 §§2.2, 2.3, 4 | RTO from SRTT and RTTVAR, K = 4, the G floor | `rtoAfter`, `RtoProfile` |
| 6298 §2.5 | A maximum RTO, if any, is at least 60 seconds | `EndpointConfig.Valid` |
| 6298 §3; 9293 §3.8.1 (MUST-18) | Karn's algorithm; one measurement per RTT | `RttSamplesOk`, `RttPerRttOk` |
| 6298 §5 | Never retransmit less than one RTO after the previous transmission | `RetransmitTimingOk`, `TimerExpiryOk` |
| 6298 §5.5 | Back off the timer on expiry | `rtoStep`, `RetransmitTimingOk` |
| 6298 §5.7 | Three seconds after a short SYN timeout | `rtoStep` |
| 2018 §5.1 | After a timeout ignore prior SACK information | `TimeoutResendOk` |
| 2018 §5; 6675 §4 | Text the peer has reported is skipped in every later transmission | `SackedSkipOk` |
| 9293 §3.8.3 (MUST-20..23) | R1 negative advice, R2 close, SYN R2 at least three minutes | `R1Ok`, `R2Ok`, `TimeoutCloseOk`, `TimerExpiryOk` |
| 9293 §3.8.4 (MUST-24..29) | Keep-alives off by default, only when idle, two unanswered probes | `KeepAliveOk`, `TimeoutCloseOk` |
| 9293 §3.8.6.1 (MUST-37) | Answered zero-window probes keep the connection open | `TimeoutCloseOk` |
| 5681 §2 | Data stays within SND.UNA + min(cwnd, rwnd) | `CwndBoundOk` |
| 5681 §§3.1, 3.2 | IW, slow start, congestion avoidance, loss reactions | `CongestionStepOk`, `CaPerRttOk` |
| 5681 §3.2 step 1 | Limited transmit leaves cwnd; with SACK only on new SACK information | `CongestionStepOk`, `CwndBoundOk` |
| 3168 §6.1.2 | ECE at a one-segment window restarts the timer | `EceTimerOk` |
| 5681 §4.3 | Advanced loss recovery: equation (4) at the first loss, half the outstanding segments per RTT, cwnd at most ssthresh and congestion avoidance after repair, lowered twice | `LossRecoveryOk`, `recoveryRetransmit`, `lossEpisode` |
| 9293 §3.9.1.1 (MUST-45) | The same local address on every segment | `LocalAddressOk` |
| 9293 §3.9.1.2 (MUST-60) | Never buffer data indefinitely | `NoIndefiniteBuffering` |
| 9293 §§3.8.6, 3.8.6.1 (MUST-35, MUST-36) | Probe a zero window, regularly, while there is data to send | `ZeroWindowProbed` |
| 9293 §3.9.2 (MUST-50) | Ignore IP options TCP does not understand | `IpOptionsIgnored`, `ReturnRouteFromOptionOk` |
| 9293 §3.6 (MUST-12) | Tell the application whether the close was normal or an abort | `CloseReportOk` |
| 9293 §3.8.5 (MUST-32) | Report urgent data to the application | `UrgentReportOk` |
| 9293 §3.9.1.1 (MUST-41, MUST-42) | Passive OPEN creates a new record; LISTEN beside SYN-SENT | `HostOpenOk` |
| 9293 §3.9.1.1 (MUST-43, MUST-44, MUST-46) | Local address, source selection, invalid remote | `OpenOk` |
| 9293 §3.10.1 | Active OPEN: the SYN is sent | `ActiveOpenSentOk`, `EndpointFinished` |
| 9293 §3.9.1.2 (MUST-61) | PSH on the last buffered segment | `PushOk` |
| 9293 §§3.9.1.2, 3.10.2 | SEND's octets are sent, first come first served; no SEND after CLOSE | `SendDataOk`, `SendAfterCloseOk` |
| 9293 §§3.9.1.3, 3.10, 3.10.3, 3.10.7.4; 2018 §8 | RECEIVE returns the peer's octets in sequence order, each the one taken while new | `ReceiveDataOk`, `peerOctets` |
| 9293 §§3.6, 3.6.1 (MUST-12) | Octets acknowledged stay readable after the end; then how the connection ended | `UserCallsStateOk`, `RefusedOk`, `heldAfterEnd`, `EndReportOk`, `NothingLeft` |
| 9293 §§3.9.1.4, 3.10.4 | CLOSE: the FIN after all SENDs, and it is sent | `FinAfterCloseOk`, `EndpointFinished` |
| 9293 §3.10.4 | CLOSE in LISTEN or SYN-SENT deletes the connection; queued SENDs get "error: closing" | `CloseCallOk` |
| 9293 §§3.9.1.1 (MUST-46), 3.10.1 to 3.10.6 | When a call is answered with an error and not serviced | `RefusedOk`, `OpenOk` |
| 9293 §§3.9.1.6, 3.10.5 | ABORT: the RST, nothing else, then deletion | `AbortCallOk`, `EndpointFinished` |
| 9293 §§3.1 (MUST-7), 3.6 (SHLD-3), 3.8.6.1, 3.9.2.2 (SHLD-26), 3.10.5; 6429 §§1, 4 | An abort deletion has one of the causes the RFC gives, resource management's included | `AbortCloseOk` |
| 9293 §3.10.8 | On expiry of the retransmission timer, send SND.UNA again | `RetransmittedOnExpiry`, `EndpointFinished` |
| 9293 §3.10.8; 6298 §5 | On an endless run, an outstanding SND.UNA is sent again unless acknowledged first | `RetransmittedInRun` |
| 9293 §§3.10.1, 3.10.4, 3.10.5 | On an endless run, the application's ABORT ends the connection, its CLOSE sends the FIN or ends it, its active OPEN sends the SYN | `CallsCarriedOutInRun` |
| 9293 §3.9.1.8 (MUST-47) | Report soft errors and excessive retransmissions | `IcmpOk`, `R1Ok` |
| 9293 §3.9.2.1 (MUST-49, MUST-51..53) | TTL, source route, return route | `IpFieldsOk` |
| 9293 §3.9.2.2 (MUST-55, MUST-56) | Discard Source Quench; soft errors never abort | `IcmpOk` |

SHOULD-level rules, in `EndpointRecommended`: RFC 6298 §§2.1, 2.3, 2.4 (one
second initial RTO and floor, the weights 1/8 and 1/4) and §§5.1-5.4 (the
recommended timer); RFC 9293 §3.7.4 Nagle (SHLD-7); §3.8.6.2.1 sender SWS
avoidance and §3.8.6.2.2 receiver SWS avoidance (the algorithms the RFC
gives for MUST-38 and MUST-39); §3.8.6.1 probe timing (SHLD-29, SHLD-30);
§3.8.3 SHLD-9, SHLD-10, SHLD-11; §3.8.4 SHLD-12; RFC 5681 §3.2 fast
retransmit and §4.1 idle restart; RFC 6191 §2 TIME-WAIT reuse (SHLD-4);
§3.4.3 quiet time; §§3.9.1.9, 3.9.2.1, 3.9.2.2 SHLD-22, SHLD-24, SHLD-25,
SHLD-26; RFC 9293 §3.7.3 SHLD-6, the MSS from the smallest effective MTU
(`MssFromSmallestMtuOk`).

Rules stated over more than one log, or as an interface:

* MUST-17 (a way to disable Nagle), MUST-21 (set R2), MUST-24 and MUST-27
  (keep-alive switch and interval), MUST-33, MUST-48, MUST-49 ask for an
  interface: the calls are `UserCall.setNagle`, `setR2`, `setKeepAlive`,
  `setDiffserv`, `setTtl`, and `Report.urgent` carries what remains. A log
  shows the calls that were made, and the rules here use the value each
  sets.
* MUST-50 (ignore IP options TCP does not understand) is a rule over the
  runs an implementation can produce, not over one log: `IpOptionsIgnored`.
* MUST-60 (never buffer data indefinitely) is a rule over endless runs:
  `NoIndefiniteBuffering`. So are MUST-35 and MUST-36 (probe a zero window
  regularly): `ZeroWindowProbed`, and the retransmission timer of RFC 9293
  §3.10.8 and RFC 6298 §5, which expires while anything is outstanding:
  `RetransmittedInRun`; and the application's ABORT, CLOSE and active OPEN,
  carried out: `CallsCarriedOutInRun`.
-/
