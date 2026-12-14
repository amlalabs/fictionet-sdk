import TcpProtoSpec.HandshakeDebt.RetryAck
import AddressesRoutes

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
it that is not a segment sent, a report or another record TCP makes beside
it (`lastCause`).

| RFC section | Requirement | Definition |
| --- | --- | --- |
| 6298 §§2.2, 2.3, 4 | RTO from SRTT and RTTVAR, K = 4, the G floor | `rtoAfter`, `RtoProfile` |
| 6298 §2.5 | A maximum RTO, if any, is at least 60 seconds | `EndpointConfig.Valid` |
| 6298 §3; 9293 §3.8.1 (MUST-18) | Karn's algorithm; one measurement per RTT | `RttSamplesOk`, `RttPerRttOk` |
| 6298 §5 | Never retransmit less than one RTO after the previous transmission | `RetransmitTimingOk` |
| 6298 §5.5 | Back off the timer on expiry | `rtoStep`, `RetransmitTimingOk` |
| 6298 §5.7 | Three seconds after a short SYN timeout | `rtoStep` |
| 2018 §5.1 | After a timeout ignore prior SACK information | `TimeoutResendOk` |
| 9293 §3.8.3 (MUST-20..23) | R1 negative advice, R2 close, SYN R2 at least three minutes | `R1Ok`, `R2Ok`, `TimeoutCloseOk` |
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

namespace TcpProtoSpec

/-! ## Rationals for the RTO -/

/-- The prefixes of a list with each element, oldest first. -/
def prefixesAux {α : Type} (acc : List α) : List α → List (List α × α)
  | [] => []
  | e :: r => (acc, e) :: prefixesAux (acc ++ [e]) r

def prefixes {α : Type} (l : List α) : List (List α × α) := prefixesAux [] l

private theorem prefixesAux_append_singleton {α : Type} (pre init : List α) (e : α) :
    prefixesAux pre (init ++ [e]) = prefixesAux pre init ++ [(pre ++ init, e)] := by
  induction init generalizing pre with
  | nil => simp [prefixesAux]
  | cons x xs ih =>
    simp only [List.cons_append, prefixesAux]
    rw [ih (pre ++ [x]), List.append_assoc, List.singleton_append]

theorem prefixes_append_singleton {α : Type} (init : List α) (e : α) :
    prefixes (init ++ [e]) = prefixes init ++ [(init, e)] := by
  simpa [prefixes] using prefixesAux_append_singleton [] init e

/-! ## The application and IP interfaces (RFC 9293 §3.9) -/

/- RFC 9293 §3.8.3, verbatim:

  (a)  There are two thresholds R1 and R2 measuring the amount of
       retransmission that has occurred for the same segment.  R1 and
       R2 might be measured in time units or as a count of
       retransmissions (with the current RTO and corresponding backoffs
       as a conversion factor, if needed).
-/

/-- A retransmission threshold, R1 or R2 (RFC 9293 §3.8.3 (a)): "R1 and R2
might be measured in time units or as a count of retransmissions (with the
current RTO and corresponding backoffs as a conversion factor, if
needed)". `count n` is reached at the n-th transmission of the segment,
`elapsed ms` once `ms` milliseconds have passed since its first.
`timeouts n` counts each due retransmission timeout once, and
`timeoutsAndElapsed n ms` requires both limits. `both a b` requires both
thresholds, in whatever units they are measured. -/
inductive Threshold where
  | count (transmissions : Nat)
  | elapsed (ms : Nat)
  | timeouts (expiries : Nat)
  | timeoutsAndElapsed (expiries ms : Nat)
  | both (a b : Threshold)
deriving DecidableEq, Repr

/-- An ICMP or ICMPv6 error passed up by the carrier for a segment TCP sent
(RFC 9293 §3.9.2.2), as the facts the carrier hands up with it: the family
it came in, the message's type, code and the four octets after its checksum
(RFC 792; RFC 4443 §2.1), how many octets the message held, the quoted
packet's protocol, addresses, Total Length and header length (RFC 1122
§3.2.2: the error returns the datagram's IP header; RFC 791 §3.1), and the
quoted transport octets after that header (RFC 792: "the first 64 bits of
the original datagram's data"; RFC 4443 §2.4 (c)). `Message` is the
semantic ICMP type, which the ICMP protocol owns. -/
structure IcmpError (Message : Type) where
  /-- The error came in ICMPv6 (RFC 4443) rather than ICMP (RFC 792). -/
  ipv6 : Bool
  /-- The octets of the ICMP message. -/
  messageLength : Nat
  /-- The Type field (RFC 792; RFC 4443 §2.1). -/
  type : Nat
  /-- The Code field (RFC 792; RFC 4443 §2.1). -/
  code : Nat
  /-- The four octets after the checksum: unused, a pointer, or a next-hop
  MTU (RFC 1191 §4; RFC 4443 §3.2). -/
  rest : List UInt8
  /-- The quoted packet's protocol (RFC 1122 §3.2.2). -/
  protocol : Nat
  /-- The quoted packet's source and destination addresses. -/
  quotedSource : AddressesRoutes.Address
  quotedDestination : AddressesRoutes.Address
  /-- The quoted IPv4 Total Length and header length in octets (RFC 791
  §3.1; RFC 1191 §5); IPv6 quotes leave them unread. -/
  quotedTotalLength : Nat
  quotedHeaderLength : Nat
  /-- The quoted transport octets. -/
  quoted : List UInt8
  message : Message

/-- An IPv4 header length IHL x 4 for an IHL of 5 to 15 (RFC 791 §3.1). -/
def ipv4HeaderLengthOk (n : Nat) : Bool := n % 4 == 0 && 20 ≤ n && n ≤ 60

/-- An address of the IPv6 family. -/
def addressIpv6 : AddressesRoutes.Address → Bool
  | .v4 _ => false
  | .v6 _ => true

/- RFC 9293 §3.9.2.2, verbatim:

  Source Quench
    TCP implementations MUST silently discard any received ICMP Source
    Quench messages (MUST-55).  See [11] for discussion.
-/

/-- RFC 9293 §3.9.2.2, Source Quench: "TCP implementations MUST silently
discard any received ICMP Source Quench messages (MUST-55)." -/
def IcmpError.sourceQuench {Message : Type} (e : IcmpError Message) : Bool :=
  !e.ipv6 && e.type == 4

/- RFC 9293 §3.9.2.2, verbatim:

  Soft Errors
    For IPv4 ICMP, these include: Destination Unreachable -- codes 0,
    1, 5; Time Exceeded -- codes 0, 1; and Parameter Problem.

    For ICMPv6, these include: Destination Unreachable -- codes 0, 3;
    Time Exceeded -- codes 0, 1; and Parameter Problem -- codes 0, 1,
    2.
-/

/-- RFC 9293 §3.9.2.2, Soft Errors: "For IPv4 ICMP, these include:
Destination Unreachable -- codes 0, 1, 5; Time Exceeded -- codes 0, 1; and
Parameter Problem." "For ICMPv6, these include: Destination Unreachable --
codes 0, 3; Time Exceeded -- codes 0, 1; and Parameter Problem -- codes 0,
1, 2." -/
def IcmpError.soft {Message : Type} (e : IcmpError Message) : Bool :=
  if e.ipv6 then
    (e.type == 1 && (e.code == 0 || e.code == 3)) ||
    (e.type == 3 && (e.code == 0 || e.code == 1)) ||
    (e.type == 4 && (e.code == 0 || e.code == 1 || e.code == 2))
  else
    (e.type == 3 && (e.code == 0 || e.code == 1 || e.code == 5)) ||
    (e.type == 11 && (e.code == 0 || e.code == 1)) ||
    e.type == 12

/- RFC 9293 §3.9.2.2, verbatim:

  Hard Errors
    For ICMP these include Destination Unreachable -- codes 2-4.
-/

/- RFC 5927 §5.1, verbatim:

  While [RFC4443] did not exist when [RFC1122] was published, one could
  extrapolate the concept of "hard errors" to ICMPv6 error messages of
  type 1 (Destination Unreachable), codes 1 (communication with
  destination administratively prohibited), and 4 (port unreachable).
-/

/-- RFC 9293 §3.9.2.2 and RFC 5927 §5.1: IPv4 ICMP Destination Unreachable
codes 2-4, and ICMPv6 Destination Unreachable codes 1 and 4. -/
def IcmpError.hard {Message : Type} (e : IcmpError Message) : Bool :=
  if e.ipv6 then e.type == 1 && (e.code == 1 || e.code == 4)
  else e.type == 3 && (e.code == 2 || e.code == 3 || e.code == 4)

/- RFC 5927 §4.1, verbatim:

  These implementations check that the TCP sequence number contained in
  the payload of the ICMP error message is within the range
  SND.UNA =< SEG.SEQ < SND.NXT.  This means that they require that the
  sequence number be within the range of the data already sent but not
  yet acknowledged.  If an ICMP error message does not pass this check,
  it is discarded.
-/

/-- The quoted TCP sequence number from the ICMP payload (bytes 4..7 of the
quoted TCP header), when at least 8 octets of the TCP header are present
(RFC 9293 §3.9.2.2; RFC 5927 §4.1). -/
def IcmpError.quotedSeq {Message : Type} (e : IcmpError Message) : Option UInt32 :=
  if 8 ≤ e.quoted.length then some (UInt32.ofNat (be32At e.quoted 4)) else none

/-- RFC 5927 §4.1 validation: an ISS must have been chosen (so `LISTEN` and
pre-SYN states have no in-flight sequence numbers), the ICMP error must carry
at least 8 octets of the quoted TCP header, and its quoted sequence number must
lie in `[SND.UNA, SND.NXT)`. -/
def IcmpError.seqInFlight {Message : Type} (a : Agreed) (p : List Event)
    (e : IcmpError Message) : Bool :=
  let st := sndState a p
  if st.iss.isSome then
    match e.quotedSeq with
    | some sq => le32 st.una sq && lt32 sq st.nxt
    | none => false
  else false

/- RFC 5927 §5.2, verbatim:

      This error message indicates that an intermediate node needed to
      fragment a datagram, but the DF (Don't Fragment) bit in the IP
      header was set.  It is considered a "soft error" when TCP
      implements PMTUD, and a "hard error" if TCP does not implement
      PMTUD.
-/

/-- An explicit next-hop MTU determines a transport limit. A legacy zero
report leaves the search policy free to choose a lower estimate. -/
inductive PathMtuFeedback where
  | explicit (limit : Nat)
  | legacy (currentLimit : Nat) (alreadyBelowQuote : Bool)
  deriving DecidableEq, Repr

/-- Path MTU feedback already routed to this connection. A valid explicit
report can only lower the current transport limit; its limit is taken no
lower than `flooredLimit` (532; an IPv6 one is always higher), and counts only
when that still lowers the limit. Legacy zero reports do not select a search
algorithm (RFC 1191 §§3, 5, 6.4), and count only while the limit is above
that floor (see `rfc/tcp/DEVIATIONS.md` under Send MSS floor of 48). -/
def IcmpError.pathMtuFeedback {Message : Type} (e : IcmpError Message)
    (a : Agreed) (p : List Event) (currentLimit : Nat) : Option PathMtuFeedback := do
  guard (e.protocol == 6 && decide (2 ≤ e.messageLength) && e.seqInFlight a p)
  let explicitFeedback := fun limit => do
    guard (decide (limit < currentLimit))
    pure (PathMtuFeedback.explicit limit)
  if e.ipv6 then
    guard (e.type == 2)
    let mtu := be32At e.rest 0
    guard (decide (1280 ≤ mtu))
    explicitFeedback (flooredLimit (mtu - 40))
  else
    guard (e.type == 3 && e.code == 4)
    let mtu := be16At e.rest 2
    if mtu ≠ 0 then
      guard (decide (68 ≤ mtu))
      explicitFeedback (flooredLimit (mtu - 20))
    else
      let total := e.quotedTotalLength
      guard (decide (0 < total))
      guard (decide (minPathMtu4 - 20 < currentLimit))
      let options := if tsOkNow a p then 12 else 0
      let currentMtu := min currentLimit (sendMssNow .v4 a p + 20 + options) + 20
      let quotedLength := if currentMtu ≤ total then total - e.quotedHeaderLength else total
      pure (.legacy currentLimit (decide (currentLimit + 20 < quotedLength)))

/- RFC 9293 §3.9.1.1, verbatim:

  Format: OPEN (local port, remote socket, active/passive [, timeout]
  [, Diffserv field] [, security/compartment] [, local IP address] [,
  options]) -> local connection name
-/

/- RFC 9293 §3.9.1.2, verbatim:

  Format: SEND (local connection name, buffer address, byte count,
  URGENT flag [, PUSH flag] [, timeout])
-/

/- RFC 9293 §3.7.4, verbatim:

  A TCP implementation SHOULD implement the Nagle algorithm to coalesce
  short segments (SHLD-7).  However, there MUST be a way for an
  application to disable the Nagle algorithm on an individual
  connection (MUST-17).  In all cases, sending data is also subject to
-/

/- RFC 9293 §3.8.3, verbatim:

  (d)  An application MUST (MUST-21) be able to set the value for R2
       for a particular connection.  For example, an interactive
       application might set R2 to "infinity", giving the user control
       over when to disconnect.
-/

/- RFC 9293 §3.8.4, verbatim:

  SND.NXT-1 and may or may not contain one garbage octet of data.  If
  keep-alives are included, the application MUST be able to turn them
  on or off for each TCP connection (MUST-24), and they MUST default to
  off (MUST-25).

  Keep-alive packets MUST only be sent when no sent data is
  outstanding, and no data or acknowledgment packets have been received
  for the connection within an interval (MUST-26).  This interval MUST
  be configurable (MUST-27) and MUST default to no less than two hours
  (MUST-28).
-/

/- RFC 9293 §3.9.1.8, verbatim:

  However, an application program that does not want to receive such
  ERROR_REPORT calls SHOULD be able to effectively disable these calls
  (SHLD-20).
-/

/- RFC 9293 §3.9.1.9, verbatim:

  The application layer MUST be able to specify the Differentiated
  Services field for segments that are sent on a connection (MUST-48).
-/

/- RFC 9293 §3.9.2, verbatim:

  Time to Live (TTL):  The TTL value used to send TCP segments MUST be
     configurable (MUST-49).
-/

/-- Calls the application makes on this connection (RFC 9293 §3.9.1).

* `openActive local remoteBroadcast route`: OPEN with the active flag
  (§3.9.1.1). `local` is the optional "local IP address" parameter (MUST-43);
  `remoteBroadcast` is IP's verdict that the remote address is a directed
  broadcast address, which the address alone cannot show; `route` is a
  source route the application gives (MUST-51).
* `openPassive local`: OPEN with the passive flag.
* `send data urgent push`: a SEND that TCP accepted, of the octets `data`
  in the user's buffer (§3.9.1.2, "This call causes the data contained in
  the indicated user buffer to be sent"). `push` is the PUSH flag; an
  interface without PUSH flags passes `true` (`EndpointConfig.pushFlags`).
  A SEND answered with an error (§3.10.2) is not entered.
* `receive data`: a RECEIVE that returned the octets `data` (§3.9.1.3,
  "the return code is accompanied by both a buffer pointer and a byte count
  indicating the actual length of the data received").
* `close`, `abort`: CLOSE and ABORT (§§3.9.1.4, 3.9.1.6).
* `setNagle on`: MUST-17, "there MUST be a way for an application to disable
  the Nagle algorithm on an individual connection".
* `setR2 r2`: MUST-21, "An application MUST (MUST-21) be able to set the
  value for R2 for a particular connection"; `none` is "infinity".
* `setUserTimeout ms`: the OPEN or SEND timeout (§3.9.1.1: "If data is not
  successfully delivered to the destination within the timeout period, the
  TCP endpoint will abort the connection").
* `setKeepAlive on idle`: MUST-24 and MUST-27.
* `setReports on`: SHLD-20, disabling ERROR_REPORT calls.
* `setDiffserv value`, `setTtl value`: MUST-48, MUST-49.
* `setChallengeLimit n`, `setChallengeInterval ms`: RFC 5961 §7, "The
  system administrator can configure the number of challenge ACKs that can
  be sent out in a given interval"; "The values for both the time and number
  of ACKs SHOULD be tunable". -/
/- RFC 9293 §3.10.6, verbatim:

  3.10.6.  STATUS Call

     CLOSED STATE (i.e., TCB does not exist)

     *  If the user should not have access to such a connection, return
        "error: connection illegal for this process".

     *  Otherwise, return "error: connection does not exist".
-/

inductive UserCall where
  | openActive (localAddress : Option AddressesRoutes.Address) (remoteBroadcast : Bool) (route : Option (List Nat))
  | openPassive (localAddress : Option AddressesRoutes.Address)
  | send (data : Bytes) (urgent push : Bool)
  | receive (data : Bytes)
  | close
  | release
  | abort
  | status
  | setNagle (on : Bool)
  | setCubic (on : Bool)
  | setTimestampOffer (on : Bool)
  | setEcnOffer (on : Bool)
  | setAckDelay (ms : Nat)
  | setR2 (r2 : Option Threshold)
  | setUserTimeout (ms : Option Nat)
  | setFinTimeout (ms : Nat)
  | setKeepAlive (on : Bool) (idleMs : Nat)
  | setReports (on : Bool)
  | setDiffserv (value : Nat)
  | setTtl (value : Nat)
  | setChallengeLimit (n : Nat)
  | setChallengeInterval (ms : Nat)
deriving DecidableEq, Repr

/- RFC 9293 §3.9.1.8, verbatim:

  There MUST be a mechanism for reporting soft TCP error conditions to
  the application (MUST-47).  Generically, we assume this takes the
  form of an application-supplied ERROR_REPORT routine that may be
  upcalled asynchronously from the transport layer:

     ERROR_REPORT(local connection name, reason, subreason)

  The precise encoding of the reason and subreason parameters is not
  specified here.  However, the conditions that are reported
  asynchronously to the application MUST include:

  *  ICMP error message arrived (see Section 3.9.2.2 for description of
     handling each ICMP message type since some message types need to
     be suppressed from generating reports to the application)

  *  Excessive retransmissions (see Section 3.8.3)

  *  Urgent pointer advance (see Section 3.8.5)
-/

/- RFC 9293 §3.8.5, verbatim:

  A TCP implementation MUST (MUST-32) inform the application layer
  asynchronously whenever it receives an urgent pointer and there was
  previously no pending urgent data, or whenever the urgent pointer
  advances in the data stream.  The TCP implementation MUST (MUST-33)
  provide a way for the application to learn how much urgent data
  remains to be read from the connection, or at least to determine
  whether more urgent data remains to be read [19].
-/

/-- What TCP tells the application (RFC 9293 §§3.6, 3.8.3, 3.8.5, 3.9.1.8,
3.10.4). `urgent remaining` gives the urgent octets still to be read
(MUST-33). -/
inductive Report where
  | closedNormally
  | aborted
  /-- "connection refused" (§3.10.7.4, second check, SYN-RECEIVED STATE):
  "If this connection was initiated with an active OPEN (i.e., came from
  SYN-SENT state), then the connection was refused; signal the user
  "connection refused"". -/
  | refused
  /-- "error: closing" (§3.10.4, SYN-SENT STATE): "Delete the TCB and return
  "error: closing" responses to any queued SENDs". -/
  | closing
  /-- ICMP error message arrived: its ICMP version, Type and Code as the
  reason and subreason of ERROR_REPORT (§3.9.1.8). -/
  | icmp (ipv6 : Bool) (type code : Nat)
  | excessiveRetransmission
  | urgent (remaining : Nat)
  /-- "error: connection aborted due to user timeout" (RFC 9293 §3.10.8). -/
  | userTimeout
  /-- A peer reset, in-window SYN, hard ICMP error, or R2 timeout returned a
  passively opened SYN-RECEIVED connection to LISTEN (§3.10.7.4, §3.8.3,
  RFC 1122 §4.2.3.9) while SENDs it queued (RFC 9293 §3.10.2, SYN-RECEIVED
  STATE: "Queue the data for transmission after entering ESTABLISHED state")
  were unsent: `octets` of them went with it, accumulated with those of earlier
  such connections on the record whose notice the user has not yet taken. -/
  | abandoned (octets : Nat)
deriving DecidableEq, Repr

/- RFC 9293 §3.10.1, OPEN Call, verbatim:

   CLOSED STATE (i.e., TCB does not exist)

   *  Create a new transmission control block (TCB) to hold connection
      state information.  Fill in local socket identifier, remote
      socket, Diffserv field, security/compartment, and user timeout
      information.  Note that some parts of the remote socket may be
      unspecified in a passive OPEN and are to be filled in by the
      parameters of the incoming SYN segment.  Verify the security and
      Diffserv value requested are allowed for this user, if not, return
      "error: Diffserv value not allowed" or "error: security/
      compartment not allowed".  If passive, enter the LISTEN state and
      return.  If active and the remote socket is unspecified, return
      "error: remote socket unspecified"; if active and the remote
      socket is specified, issue a SYN segment.  An initial send
      sequence number (ISS) is selected.  A SYN segment of the form
      <SEQ=ISS><CTL=SYN> is sent.  Set SND.UNA to ISS, SND.NXT to ISS+1,
      enter SYN-SENT state, and return.

   *  If the caller does not have access to the local socket specified,
      return "error: connection illegal for this process".  If there is
      no room to create a new connection, return "error: insufficient
      resources".

   LISTEN STATE

   *  If the OPEN call is active and the remote socket is specified,
      then change the connection from passive to active, select an ISS.
      Send a SYN segment, set SND.UNA to ISS, SND.NXT to ISS+1.  Enter
      SYN-SENT state.  Data associated with SEND may be sent with SYN
      segment or queued for transmission after entering ESTABLISHED
      state.  The urgent bit if requested in the command must be sent
      with the data segments sent as a result of this command.  If there
      is no room to queue the request, respond with "error: insufficient
      resources".  If the remote socket was not specified, then return
      "error: remote socket unspecified".

   SYN-SENT STATE

   SYN-RECEIVED STATE

   ESTABLISHED STATE

   FIN-WAIT-1 STATE

   FIN-WAIT-2 STATE

   CLOSE-WAIT STATE

   CLOSING STATE

   LAST-ACK STATE

   TIME-WAIT STATE

   *  Return "error: connection already exists".

   RFC 9293 §3.10.2, SEND Call, LISTEN STATE, verbatim:

   *  If the remote socket is specified, then change the connection from
      passive to active, select an ISS.  Send a SYN segment, set SND.UNA
      to ISS, SND.NXT to ISS+1.  Enter SYN-SENT state.  Data associated
      with SEND may be sent with SYN segment or queued for transmission
      after entering ESTABLISHED state.  The urgent bit if requested in
      the command must be sent with the data segments sent as a result
      of this command.  If there is no room to queue the request,
      respond with "error: insufficient resources".  If the remote
      socket was not specified, then return "error: remote socket
      unspecified".

   RFC 9293 §3.10.2, SEND Call, verbatim:

     CLOSED STATE (i.e., TCB does not exist)

     *  If the user does not have access to such a connection, then
        return "error: connection illegal for this process".

     *  Otherwise, return "error: connection does not exist".

     SYN-SENT STATE

     SYN-RECEIVED STATE

     *  Queue the data for transmission after entering ESTABLISHED
        state.  If no space to queue, respond with "error: insufficient
        resources".

     ESTABLISHED STATE

     CLOSE-WAIT STATE

     *  Segmentize the buffer and send it with a piggybacked
        acknowledgment (acknowledgment value = RCV.NXT).  If there is
        insufficient space to remember this buffer, simply return "error:
        insufficient resources".

     FIN-WAIT-1 STATE

     FIN-WAIT-2 STATE

     CLOSING STATE

     LAST-ACK STATE

     TIME-WAIT STATE

     *  Return "error: connection closing" and do not service request.
-/

/-- The errors TCP answers an application call with and does not service it
(RFC 9293 §3.10), each the RFC's own words where it gives them.

The other errors of §3.10.1 are not here, since nothing in this interface
can give rise to them: "error: Diffserv value not allowed" and "error:
security/compartment not allowed" answer an OPEN whose requested Diffserv
or security value is not allowed for this user, and this interface's OPEN
carries neither (the Diffserv field is set by `UserCall.setDiffserv`,
MUST-48, and the RFC gives no error for that); "error: connection illegal
for this process" answers a caller without access to the socket, and the
interface has no access control. -/
inductive CallError where
  /-- "error: insufficient resources" (§§3.10.1, 3.10.2, 3.10.3). -/
  | insufficientResources
  /-- "error: connection closing" (§§3.10.2, 3.10.3, 3.10.4). -/
  | connectionClosing
  /-- "error: connection does not exist" (§§3.10.2 to 3.10.6). -/
  | connectionDoesNotExist
  /-- "error: connection already exists" (§3.10.1). -/
  | connectionAlreadyExists
  /-- "error: remote socket unspecified" (§§3.10.1, 3.10.2, LISTEN STATE). -/
  | remoteSocketUnspecified
  /-- §3.9.1.1: "A TCP implementation MUST reject as an error a local OPEN
  call for an invalid remote IP address (e.g., a broadcast or multicast
  address) (MUST-46)." The RFC gives the error no wording. -/
  | invalidRemote
deriving DecidableEq, Repr

/- RFC 9293 §3.9.2, verbatim:

  If the lower-level protocol is IPv4, it provides arguments for a type
  of service (used within the Differentiated Services field) and for a
  time to live.  TCP uses the following settings for these parameters:

  Diffserv field:  The IP header value for the Diffserv field is given
     by the user.  This includes the bits of the Diffserv Codepoint
     (DSCP).

  Time to Live (TTL):  The TTL value used to send TCP segments MUST be
     configurable (MUST-49).
-/

/- RFC 9293 §3.8.6.2.2, verbatim:

  Suppose the total receive buffer space is RCV.BUFF.  At any given
  moment, RCV.USER octets of this total may be tied up with data that
  has been received and acknowledged but that the user process has not
  yet consumed.  When the connection is quiescent, RCV.WND = RCV.BUFF
  and RCV.USER = 0.
-/

/-- The IP fields of one sent segment, beside `TcpProtoSpec.Tx` (RFC 9293
§§3.9.1.9, 3.9.2, 3.9.2.1). RCV.BUFF and RCV.USER (§3.8.6.2.2) are not
values the segment reports: RCV.BUFF is configured (`LocalConfig.rcvBuff`)
and RCV.USER is read from the log (`rcvUserNow`). -/
structure SendMore where
  diffserv : Nat
  ttl : Nat
  sourceRoute : Option (List Nat)
  /-- The local IP address TCP hands IP for this segment (RFC 9293
  §3.9.1.1, MUST-45). -/
  localAddress : AddressesRoutes.Address
deriving DecidableEq, Repr

/- RFC 9293 §3.9.2.1, verbatim:

  When a TCP connection is OPENed passively and a packet arrives with a
  completed IP Source Route Option (containing a return route), TCP
  implementations MUST save the return route and use it for all
  segments sent on this connection (MUST-53).  If a different source
-/

/-- What IP passed up with a received segment beside `TcpProtoSpec.Rx`
(whose `arrival` carries the return route of a completed IP Source Route
option, RFC 9293 §3.9.2.1). -/
structure RecvMore where
  /-- The local IP address the segment was addressed to (MUST-45). -/
  localAddress : AddressesRoutes.Address
  /-- The IP options IP passed up with the segment, as (option type,
  option data) (RFC 9293 §3.9.2, MUST-50). -/
  ipOptions : List (Nat × List UInt8)
deriving DecidableEq, Repr

/- RFC 5681 §3.1, verbatim:

  The slow start and congestion avoidance algorithms MUST be used by a
  TCP sender to control the amount of outstanding data being injected
  into the network.  To implement these algorithms, two variables are
  added to the TCP per-connection state.  The congestion window (cwnd)
  is a sender-side limit on the amount of data the sender can transmit
  into the network before receiving an acknowledgment (ACK), while the
  receiver's advertised window (rwnd) is a receiver-side limit on the
  amount of outstanding data.  The minimum of cwnd and rwnd governs
  data transmission.
-/

/-- The sender's congestion state (RFC 5681 §§2, 3.1): cwnd, ssthresh and
SMSS, in octets. -/
structure CongestionVars where
  cwnd : Nat
  ssthresh : Nat
  smss : Nat
deriving DecidableEq, Repr

/-- One entry of the endpoint log.

* `sent`, `received`: a segment of the protocol log with the values above.
* `wire e`: any other protocol log entry (never `.sent` or `.received`,
  `ShapeOk`).
* `user t c`, `report t r`: an application call and what TCP told it.
* `rtt t r`: an RTT measurement R of `r` ms was made (RFC 6298 §2).
* `rttCleared t`: SRTT and RTTVAR were cleared (RFC 6298 §5, MAY).
* `timerExpired t`: the retransmission timer expired (RFC 6298 §5).
* `keepAliveExpired t`: the keep-alive probe-limit timer expired on an idle connection.
* `ecnHoldReleased t`: the one-segment ECN pacing hold expired before the
  pending first handoff's retransmission deadline (RFC 3168 §6.1.2).
* `lowerDeferred t seq syn`: TCP handed its first sequence-occupying segment
  to the next layer, which deferred delivery.
* `negativeAdvice t`: negative advice was passed to IP (RFC 9293 §3.8.3 (b)).
* `sourceSelected t addr`: IP selected the local address `addr` (MUST-44).
* `interfaceMtus t mtus`: IP reports the effective MTUs the interface uses,
  packet to packet (§3.7.3).
* `lossDetected t y`: the sender detected the loss of the segment at
  position `y`, by any loss recovery algorithm (RFC 5681 §§3.2, 4.3).
* `congestion t c`: the congestion state from here on (RFC 5681).
* `idleRestart t c`: the congestion state from here on, set by the restart
  after an idle period (RFC 5681 §4.1). It answers no ACK, timer expiry,
  loss or ICMP error: only a `congestion` record does.
* `icmp t e`: IP passed up an ICMP error for this connection (§3.9.2.2).
* `sizeRefusal t limit`: IP refused a SEND of this connection as larger
  than it may send whole, naming the most transport octets it takes for
  that unit, `limit` (RFC 1122 §3.4; RFC 1191 §6.4, RFC 8201 §5.4). It is
  an event TCP responds to (`Entry.input`); no rule asks anything of it.
* `memoryLost t`: the host lost knowledge of the sequence numbers it used
  (§3.4.3).
* `optionReset t bytes e`: IP passed up `bytes` for this connection, whose
  option area has an illegal option length, and TCP reset the connection
  for them (§3.1, MUST-7, `RxOutcome.reset`). They leave no protocol log
  entry.
* `refused t c e`: TCP answered the application's call `c` with the error
  `e` and did not service it (§3.10, `RefusedOk`). A refused call is not a
  `user` entry: it adds nothing to what the application gave.
* `reclaimed t`: resource management asked that the connection be aborted
  to reclaim its resources (§3.8.6.1, RFC 6429 §§1, 4; `AbortCloseOk`),
  and TCP aborts it in the manner of ABORT (`Entry.abortCall`). -/
inductive Entry (Message : Type) where
  | wire (e : Event)
  | sent (x : Tx) (m : SendMore)
  | received (x : Rx) (m : RecvMore)
  | user (t : Nat) (c : UserCall)
  | report (t : Nat) (r : Report)
  | rtt (t : Nat) (sample : Nat)
  | rttCleared (t : Nat)
  | timerExpired (t : Nat)
  | orphanTimerExpired (t : Nat)
  | keepAliveExpired (t : Nat)
  | lowerDeferred (t : Nat) (seq : UInt32) (syn : Bool)
  | negativeAdvice (t : Nat)
  | sourceSelected (t : Nat) (address : AddressesRoutes.Address)
  | interfaceMtus (t : Nat) (mtus : List Nat)
  | lossDetected (t : Nat) (lost : UInt32)
  | congestion (t : Nat) (c : CongestionVars)
  | idleRestart (t : Nat) (c : CongestionVars)
  | icmp (t : Nat) (e : IcmpError Message)
  | memoryLost (t : Nat)
  | optionReset (t : Nat) (bytes : Bytes) (e : DecodeError)
  | refused (t : Nat) (c : UserCall) (e : CallError)
  | reclaimed (t : Nat)
  | ecnHoldReleased (t : Nat)
  | sizeRefusal (t : Nat) (limit : Nat)

variable {Message : Type}

def Entry.time : Entry Message → Nat
  | .wire e => e.time
  | .sent x _ => x.t
  | .received x _ => x.t
  | .user t _ | .report t _ | .rtt t _ | .rttCleared t | .timerExpired t | .keepAliveExpired t
  | .lowerDeferred t _ _
  | .negativeAdvice t | .sourceSelected t _ | .congestion t _ | .idleRestart t _ | .icmp t _
  | .memoryLost t => t
  | .interfaceMtus t _ | .lossDetected t _ | .optionReset t _ _ | .refused t _ _ | .reclaimed t
  | .ecnHoldReleased t | .orphanTimerExpired t | .sizeRefusal t _ => t

/-- The protocol log entry, if this is one. `.user t .close` projects to
`.closeRequested t` so `activeClose`, `closing`, `timeWait`, and `lastAck`
recognize active close from the CLOSE call (RFC 9293 §3.10.4). -/
def Entry.event? : Entry Message → Option Event
  | .wire e => some e
  | .sent x _ => some (.sent x)
  | .received x _ => some (.received x)
  | .user t .close => some (.closeRequested t)
  | _ => none

/-- The protocol log inside the endpoint log. -/
def proj (tr : List (Entry Message)) : List Event := tr.filterMap Entry.event?

/-- Sent and received segments are entered with their values. -/
def ShapeOk (tr : List (Entry Message)) : Prop :=
  ∀ e ∈ tr, match e with
    | .wire (.sent _) | .wire (.received _) => False
    | _ => True

/-- Times never go back. -/
def EntryTimesOk (tr : List (Entry Message)) : Prop :=
  ∀ i j : Nat, i < j → ∀ x y : Entry Message, tr[i]? = some x → tr[j]? = some y → x.time ≤ y.time

/- RFC 9293 §3.10, verbatim:

  The processing depicted in this section is an example of one possible
  implementation.  Other implementations may have slightly different
  processing sequences, but they should differ from those in this
  section only in detail, not in substance.

  The activity of the TCP endpoint can be characterized as responding
  to events.  The events that occur can be cast into three categories:
  user calls, arriving segments, and timeouts.  This section describes
  the processing the TCP endpoint does in response to each of the
  events.  In many cases, the processing required depends on the state
  of the connection.
-/

/-- An entry for an event TCP responds to (RFC 9293 §3.10: "user calls,
arriving segments, and timeouts"): a segment that arrived (with its
values, or reset for its options), an application call carried out or
refused, the expiry of the retransmission timer, and what IP or the host
hands TCP (an ICMP error, the local address IP selected, the interface
MTUs, path MTU news, a SEND refused as too large, the loss of
sequence-number memory, resource management's request). Every other entry is part of TCP's response: the
segments it sends, its reports, RTT samples, congestion and loss records,
negative advice, and the deletion. -/
def Entry.input : Entry Message → Bool
  | .received .. | .user .. | .refused .. | .timerExpired _ | .keepAliveExpired _ | .icmp .. | .sourceSelected .. => true
  | .interfaceMtus .. | .memoryLost _ | .optionReset .. | .reclaimed _ | .lowerDeferred .. => true
  | .orphanTimerExpired _ | .sizeRefusal .. => true
  | .wire (.received _) | .wire (.pathMtuReduced ..) | .wire (.pathMtuConfirmed ..) => true
  | .wire (.pathProbeRequested ..) => true
  | _ => false

/-- The entry at `k` is part of TCP's response to the entry at `i`: it
comes after it, and no event (`Entry.input`) comes between them. RFC 9293
§3.10 describes "the processing the TCP endpoint does in response to each
of the events" and lets implementations have "slightly different processing
sequences"; no RFC orders the parts of one response (the RTT sample, the
congestion window, the reports, the segments sent), so a rule that asks for
one of them asks for it in the response, not at a fixed place in it. -/
def inResponse (tr : List (Entry Message)) (i k : Nat) : Bool :=
  decide (i < k) && (List.range k).all fun j => decide (j ≤ i) || !(tr[j]?.any Entry.input)

/-- The entry right after an entry is in the response to it. -/
theorem inResponse_next (tr : List (Entry Message)) (i : Nat) : inResponse tr i (i + 1) = true := by
  unfold inResponse
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true]
  exact ⟨by omega, fun j hj => Or.inl (by omega)⟩

/-- Entries appended after `k` do not change whether `k` is in the response
to `i`. -/
theorem inResponse_append (tr tr' : List (Entry Message)) (i k : Nat) (h : k ≤ tr.length) :
    inResponse (tr ++ tr') i k = inResponse tr i k := by
  unfold inResponse
  congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  have e : ∀ j ∈ List.range k, (tr ++ tr')[j]? = tr[j]? := fun j hj => by
    rw [List.mem_range] at hj
    exact List.getElem?_append_left (by omega)
  constructor
  · intro hall j hj; rw [← e j hj]; exact hall j hj
  · intro hall j hj; rw [e j hj]; exact hall j hj

/-- An entry in the response to an entry comes after it. -/
theorem lt_of_inResponse {tr : List (Entry Message)} {i k : Nat} (h : inResponse tr i k = true) :
    i < k := by
  unfold inResponse at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-! ## What this endpoint fixes -/

/-- The RTO computation (RFC 6298 §§2, 4): the weights alpha and beta, the
clock granularity G (ms), the initial RTO, the floor of §2.4 and the
optional maximum of §2.5 (ms). -/
structure RtoProfile where
  alpha : Rat
  beta : Rat
  granularity : Rat
  initial : Rat
  floor : Rat
  cap : Option Rat

/-- The endpoint's own values (RFC 9293 §§3.8.3, 3.8.4, 3.8.6, 3.9).

* `rto`: the RTO computation.
* `r1`, `r2`: R1 and R2 for data, `r1Syn`, `r2Syn` for a SYN (§3.8.3:
  "the values of R1 and R2 may be different for SYN and data segments");
  `none` is an infinite R2.
* `keepIdle`: the default keep-alive interval (MUST-28).
* `keepAliveOctet`: configured to send the garbage octet (MAY-6).
* `pushFlags`: SEND has a PUSH flag (MAY-15).
* `nagle`: Nagle on by default.
* `diffserv`, `ttl`: the default Diffserv field and TTL.
* `reports`: ERROR_REPORT calls on by default.
* `sendFraction`, `receiveFraction`: Fs and Fr (§§3.8.6.2.1, 3.8.6.2.2).
* `overrideMs`: the sender SWS override timeout.
* `probeBackoff`: the factor by which probe intervals grow (SHLD-30).
* `challengeLimit`, `challengeIntervalMs`: the default number of challenge
  ACKs that can be sent out in a given interval, and that interval in ms
  (RFC 5961 §7). -/
structure EndpointConfig where
  rto : RtoProfile
  r1 : Threshold
  r2 : Option Threshold
  r1Syn : Threshold
  r2Syn : Option Threshold
  keepIdle : Nat
  keepAliveOctet : Bool
  pushFlags : Bool
  nagle : Bool
  diffserv : Nat
  ttl : Nat
  reports : Bool
  sendFraction : Rat
  receiveFraction : Rat
  overrideMs : Nat
  probeBackoff : Rat
  challengeLimit : Nat
  challengeIntervalMs : Nat

/-- A threshold is below another one: R2 is "a threshold R2 greater than R1"
(§3.8.3 (c)). Thresholds in different units are compared at the segment. -/
def Threshold.lt : Threshold → Threshold → Prop
  | .count a, .count b => a < b
  | .elapsed a, .elapsed b => a < b
  | .timeouts a, .timeouts b => a < b
  | _, _ => True

/- RFC 6298 §2, verbatim:

  (2.2) When the first RTT measurement R is made, the host MUST set

           SRTT <- R
           RTTVAR <- R/2
           RTO <- SRTT + max (G, K*RTTVAR)

        where K = 4.

  (2.3) When a subsequent RTT measurement R' is made, a host MUST set

           RTTVAR <- (1 - beta) * RTTVAR + beta * |SRTT - R'|
           SRTT <- (1 - alpha) * SRTT + alpha * R'
  [...]
  (2.5) A maximum value MAY be placed on RTO provided it is at least 60
        seconds.
-/

/- RFC 6298 §4, verbatim:

  However, if the K*RTTVAR term in the RTO calculation equals zero, the
  variance term MUST be rounded to G seconds (i.e., use the equation
  given in step 2.3).

      RTO <- SRTT + max (G, K*RTTVAR)
-/

/- RFC 6298 §5, verbatim:

  An implementation MUST manage the retransmission timer(s) in such a
  way that a segment is never retransmitted too early, i.e., less than
  one RTO after the previous transmission of that segment.
  [...]
  (5.5) The host MUST set RTO <- RTO * 2 ("back off the timer").  The
        maximum value discussed in (2.5) above may be used to provide
        an upper bound to this doubling operation.
-/

/- RFC 9293 §3.8.3, verbatim:

  (c)  When the number of transmissions of the same segment reaches a
       threshold R2 greater than R1, close the connection.
  [...]
  However, the values of R1 and R2 may be different for SYN and data
  segments.  In particular, R2 for a SYN segment MUST be set large
  enough to provide retransmission of the segment for at least 3
  minutes (MUST-23).  The application can close the connection (i.e.,
  give up on the open attempt) sooner, of course.
-/

/- RFC 9293 §3.8.4, verbatim:

  Keep-alive packets MUST only be sent when no sent data is
  outstanding, and no data or acknowledgment packets have been received
  for the connection within an interval (MUST-26).  This interval MUST
  be configurable (MUST-27) and MUST default to no less than two hours
  (MUST-28).
-/

/-- The zero-window accounting regime of RFC 9293 §3.8.6.1: our SYN is
acknowledged and the peer's window is zero. A retransmission timer expiry
in this regime is a zero-window probe expiry: probing a zero window is not
loss (RFC 1122 §4.2.2.17), so it is not a congestion event
(`rtoRecoveryPoint`, `lossEpisode`). -/
def zeroWindowRegime (a : Agreed) (p : List Event) : Bool :=
  (sndState a p).synAcked && adoptedZero a p

/- RFC 9293 §3.8.6.2.1, verbatim:

  Here Fs is a fraction whose recommended value is 1/2.  The override
-/

/- RFC 9293 §3.8.6.2.2, verbatim:

  where Fr is a fraction whose recommended value is 1/2, and
-/

/-- Total elapsed time (ms) covered by `n` backed-off RTO intervals starting
from `cur`, bounded by `rto.cap` if present (RFC 6298 §5.5; RFC 9293 §3.8.3
MUST-23). -/
def rtoBackoffFrom (rto : RtoProfile) (cur : Rat) : Nat → Rat
  | 0 => 0
  | k + 1 =>
    let next := match rto.cap with
      | some cap => min (2 * cur) cap
      | none => 2 * cur
    cur + rtoBackoffFrom rto next k

/-- The values the RFCs bound.

* RFC 6298 §§2.2, 2.3, 4, 5, 5.5: positive smoothing weights `0 < alpha < 1`,
  `0 < beta < 1`, positive clock granularity `0 < granularity`, positive
  initial RTO `0 < initial`, non-negative floor `0 ≤ floor ≤ initial`, and
  optional maximum `cap ≥ 60000` bounding `initial` and `floor`.
* RFC 9293 §3.8.3 (c): "a threshold R2 greater than R1".
* RFC 9293 §3.8.3 (MUST-23): `r2Syn` provides at least 3 minutes (180000 ms)
  of SYN retransmission.
* The keep-alive interval "MUST default to no less than two hours
  (MUST-28)" (RFC 9293 §3.8.4).
* RFC 9293 §§3.8.6.2.1, 3.8.6.2.2: Fs and Fr are fractions ("Fs is a
  fraction", "Fr is a fraction"). -/
def EndpointConfig.Valid (c : EndpointConfig) : Prop :=
  0 < c.rto.alpha ∧ c.rto.alpha < 1 ∧
  0 < c.rto.beta ∧ c.rto.beta < 1 ∧
  0 < c.rto.granularity ∧ 0 < c.rto.initial ∧
  0 ≤ c.rto.floor ∧ c.rto.floor ≤ c.rto.initial ∧
  (∀ cap, c.rto.cap = some cap → 60000 ≤ cap ∧ c.rto.initial ≤ cap ∧ c.rto.floor ≤ cap) ∧
  (∀ n, c.r1 = .count n → 1 ≤ n) ∧ (∀ n, c.r1Syn = .count n → 1 ≤ n) ∧
  (∀ r2, c.r2 = some r2 → c.r1.lt r2) ∧ (∀ r2, c.r2Syn = some r2 → c.r1Syn.lt r2) ∧
  (∀ ms, c.r2Syn = some (.elapsed ms) → 180000 ≤ ms) ∧
  (∀ n, c.r2Syn = some (.count n) → (180000 : Rat) ≤ rtoBackoffFrom c.rto c.rto.initial n) ∧
  2 * 60 * 60 * 1000 ≤ c.keepIdle ∧
  0 < c.sendFraction ∧ c.sendFraction ≤ 1 ∧ 0 < c.receiveFraction ∧ c.receiveFraction ≤ 1 ∧
  100 ≤ c.overrideMs ∧ c.overrideMs ≤ 1000

/-! ## Values in force -/

/-- The last application call of a kind, newest first. -/
def lastCall {α : Type} (tr : List (Entry Message)) (f : UserCall → Option α) : Option α :=
  (tr.reverse.filterMap fun e => match e with
    | .user _ c => f c
    | _ => none).head?

theorem lastCall_append {α : Type} (xs ys : List (Entry Message)) (f : UserCall → Option α) :
    lastCall (xs ++ ys) f = (lastCall ys f).or (lastCall xs f) := by
  unfold lastCall
  rw [List.reverse_append, List.filterMap_append, List.head?_append]

/-- Per-connection policy requested through SET calls. -/
structure Settings where
  nagle : Bool := true
  cubic : Bool := false
  timestamps : Bool := false
  ecn : Bool := false
  r2 : Option Threshold := none
  userTimeout : Option Nat := none
  finTimeoutMs : Nat := 60000
  keepAlive : Bool × Nat := (false, 2 * 60 * 60 * 1000)
  reports : Bool := true
  diffserv : Nat := 0
  ttl : Nat := 64
  ackDelayMs : Nat := 0
  challengeLimit : Nat := 10
  challengeIntervalMs : Nat := 1000
deriving DecidableEq, Repr

/-- A fresh connection starts with the default offered Timestamp setting. -/
def EndpointConfig.timestampsForNew (_ : EndpointConfig) : Bool := ({} : Settings).timestamps

/-- Read all settings from the latest successful calls on a connection. -/
abbrev Settings.read (defaults : Settings) (tr : List (Entry Message)) : Settings where
  nagle := (lastCall tr fun | .setNagle on => some on | _ => none).getD defaults.nagle
  cubic := (lastCall tr fun | .setCubic on => some on | _ => none).getD defaults.cubic
  timestamps := (lastCall tr fun | .setTimestampOffer on => some on | _ => none).getD defaults.timestamps
  ecn := (lastCall tr fun | .setEcnOffer on => some on | _ => none).getD defaults.ecn
  r2 := (lastCall tr fun | .setR2 r => some r | _ => none).getD defaults.r2
  userTimeout := (lastCall tr fun | .setUserTimeout ms => some ms | _ => none).getD defaults.userTimeout
  finTimeoutMs := (lastCall tr fun | .setFinTimeout ms => some ms | _ => none).getD defaults.finTimeoutMs
  keepAlive := (lastCall tr fun | .setKeepAlive on ms => some (on, ms) | _ => none).getD defaults.keepAlive
  reports := (lastCall tr fun | .setReports on => some on | _ => none).getD defaults.reports
  diffserv := (lastCall tr fun | .setDiffserv v => some v | _ => none).getD defaults.diffserv
  ttl := (lastCall tr fun | .setTtl v => some v | _ => none).getD defaults.ttl
  ackDelayMs := (lastCall tr fun | .setAckDelay ms => some (min ms 200) | _ => none).getD defaults.ackDelayMs
  challengeLimit := (lastCall tr fun | .setChallengeLimit n => some n | _ => none).getD defaults.challengeLimit
  challengeIntervalMs :=
    (lastCall tr fun | .setChallengeInterval ms => some (max 1 ms) | _ => none).getD defaults.challengeIntervalMs

theorem Settings.read_append (defaults : Settings) (xs ys : List (Entry Message)) :
    Settings.read defaults (xs ++ ys) = Settings.read (Settings.read defaults xs) ys := by
  simp only [Settings.read, lastCall_append, Option.getD_or]

/-- The host supplies the defaults for new connections. -/
abbrev settingsNow (cfg : EndpointConfig) (tr : List (Entry Message)) : Settings :=
  Settings.read {
    nagle := cfg.nagle
    r2 := cfg.r2
    keepAlive := (false, cfg.keepIdle)
    reports := cfg.reports
    diffserv := cfg.diffserv
    ttl := cfg.ttl
    challengeLimit := cfg.challengeLimit
    challengeIntervalMs := cfg.challengeIntervalMs
  } tr

/-- Whether an application call contributes to the connection's settings. -/
def UserCall.isSetting : UserCall → Bool
  | .setNagle _ | .setCubic _ | .setTimestampOffer _ | .setEcnOffer _
  | .setAckDelay _ | .setR2 _ | .setUserTimeout _ | .setFinTimeout _ | .setKeepAlive _ _
  | .setReports _ | .setDiffserv _ | .setTtl _ | .setChallengeLimit _
  | .setChallengeInterval _ => true
  | _ => false

/-- A successful SET entry contributes to the configuration history. -/
def Entry.setting : Entry Message → Bool
  | .user _ c => c.isSetting
  | _ => false

/-- A suffix without successful setting calls preserves the requested policy. -/
theorem Settings.read_of_noSettings (defaults : Settings) (tr : List (Entry Message))
    (hs : ∀ e ∈ tr, e.setting = false) : Settings.read defaults tr = defaults := by
  induction tr with
  | nil => rfl
  | cons e es ih =>
    have he := hs e List.mem_cons_self
    have hfirst : Settings.read defaults [e] = defaults := by
      cases e with
      | user t c => cases c <;> first | rfl | cases he
      | _ => rfl
    rw [show e :: es = [e] ++ es from rfl, Settings.read_append, hfirst]
    exact ih (fun e hm => hs e (List.mem_cons_of_mem _ hm))

/- RFC 9293 §3.7.4, verbatim:

  A TCP implementation SHOULD implement the Nagle algorithm to coalesce
  short segments (SHLD-7).  However, there MUST be a way for an
  application to disable the Nagle algorithm on an individual
  connection (MUST-17).  In all cases, sending data is also subject to
-/

/-- Nagle in force (MUST-17). -/
def nagleOn (cfg : EndpointConfig) (tr : List (Entry Message)) : Bool :=
  (settingsNow cfg tr).nagle

/- RFC 9438 §4.6, verbatim:

   The parameter β__cubic_ SHOULD be set to 0.7, which is different from
   the multiplicative decrease factor used in [RFC5681] (and [RFC6675])
   during fast recovery.
-/

/-- Whether RFC 9438 CUBIC congestion control is selected on this connection
(default `false`, i.e., RFC 5681 NewReno). -/
def cubicOn (tr : List (Entry Message)) : Bool :=
  (Settings.read {} tr).cubic

/-- The most recent request to offer Timestamps in a future handshake. -/
def timestampOfferNow (_a : Agreed) (tr : List (Entry Message)) : Bool :=
  (Settings.read {} tr).timestamps

/- RFC 6191 §2, verbatim:

      In the above explanation, the phrase "TCP Timestamps would be
      enabled for the new incarnation for the connection" means that the
      incoming SYN segment contains a TCP Timestamps option (i.e., the
      client has enabled TCP Timestamps), and that the SYN/ACK segment
      that would be sent in response to it would also contain a
      Timestamps option (i.e., the server has enabled TCP Timestamps).
-/

/-- The setting for a future <SYN,ACK> in response to a peer offering
Timestamps. Each new incarnation on the same connection reads the carried
SETTING calls before its opening segment. -/
def tsOfferSetting (_a : Agreed) (tr : List (Entry Message)) (_reopened : Bool) : Bool :=
  (Settings.read {} tr).timestamps

/-- Appending a successful setting call makes its value the future offer. -/
theorem tsOfferSetting_snoc_set (a : Agreed) (tr : List (Entry Message)) (reopened : Bool)
    (t : Nat) (on : Bool) :
    tsOfferSetting a (tr ++ [.user t (.setTimestampOffer on)]) reopened = on := by
  simp [tsOfferSetting, lastCall]

/-- Entries other than a timestamp setting call preserve the future offer. -/
theorem tsOfferSetting_snoc_other (a : Agreed) (tr : List (Entry Message)) (reopened : Bool)
    (e : Entry Message) (h : ∀ t on, e ≠ .user t (.setTimestampOffer on)) :
    tsOfferSetting a (tr ++ [e]) reopened = tsOfferSetting a tr reopened := by
  cases e with
  | user t c =>
    cases c <;> simp [tsOfferSetting, lastCall]
    case setTimestampOffer on => exact (h t on rfl).elim
  | _ => simp [tsOfferSetting, lastCall]

/-- The offer in effect when a passive open accepts its first peer SYN. -/
def passiveSynOffer (a : Agreed) (tr : List (Entry Message)) (reopened : Bool) : Bool :=
  match (prefixes tr).find? (fun pe => match pe.2 with
    | .received x _ => x.seg.isInitialSyn && x.d.action == .process
    | _ => false) with
  | some (beforeSyn, _) => tsOfferSetting a beforeSyn reopened
  | none => false

/- RFC 7323 §3.2, verbatim:

   A TCP MAY send the TSopt in an initial <SYN> segment (i.e., segment
   containing a SYN bit and no ACK bit), and MAY send a TSopt in
   <SYN,ACK> only if it received a TSopt in the initial <SYN> segment
   for the connection.

   RFC 6191 §2, verbatim:

      *  If TCP Timestamps would be enabled for the new incarnation of
         the connection, honor the incoming connection request (creating
         a connection in the SYN-RECEIVED state).
-/

/-- An arrival that silently drops a bare initial non-RST `<SYN>` in
`TIME-WAIT`: the exact arrival whose RFC 6191 §2 decision reads the host's
matching listener offer (falling back to the TIME-WAIT row's offer when none
matches). -/
def isTwSynDrop (a : Agreed) (p : List Event) (x : Rx) : Bool :=
  timeWait a p && x.seg.isInitialSyn && !x.seg.header.flags.rst && decide (x.d.action = .dropSilent)

/-- This side's Timestamps setting binds what it sends and what it decides
with (RFC 6191 §2, RFC 7323 §3.2, RFC 9293 §3.7.1), with a host-supplied
offer observation `staleOffer i` reserved strictly for `isTwSynDrop` arrivals.

* On a connection that never sent an initial <SYN>, the first <SYN,ACK>
  carries the Timestamps option exactly when the peer's <SYN> carried it
  and the setting offers it at SYN acceptance. Retransmissions preserve
  the option presence of the first <SYN,ACK>.
* An arrival in TIME-WAIT, or an initial <SYN> answered with a reset at
  `Phase.start` (`noSendRoom`), observes the current offer from the calls
  before it; when it is a bare initial non-RST <SYN> silently dropped in
  TIME-WAIT (`isTwSynDrop`), `(staleOffer i).getD ...` supplies the matching
  listener's offer (or falls back to the row's offer when `none`). -/
def TimestampOfferOkWith (staleOffer : Nat → List (Option Bool))
    (a : Agreed) (tr : List (Entry Message)) (reopened : Bool) : Prop :=
  (∀ j x m, tr[j]? = some (.sent x m) → x.seg.isSynAck = true →
    !(ourSyns (proj (tr.take j))).any (·.isInitialSyn) = true →
    ∀ s, peerInitialSyn (proj (tr.take j)) = some s →
      (!x.seg.tsValues.isEmpty) =
        (match (txs (proj (tr.take j))).find? (fun tx => tx.seg.isSynAck) with
        | some first => !first.seg.tsValues.isEmpty
        | none => passiveSynOffer a (tr.take j) reopened && !s.tsValues.isEmpty)) ∧
  (∀ i x m, tr[i]? = some (.received x m) →
    (timeWait a (proj (tr.take i)) = true ∨
      (phase a (proj (tr.take i)) = .start ∧ x.seg.isInitialSyn = true ∧
        x.d.action = .replyRst)) →
    if isTwSynDrop a (proj (tr.take i)) x then
      match staleOffer i with
      | [] => x.d.timestampOffer = tsOfferSetting a (tr.take i) reopened
      | opts => ∀ o ∈ opts, x.d.timestampOffer = o.getD (tsOfferSetting a (tr.take i) reopened)
    else x.d.timestampOffer = tsOfferSetting a (tr.take i) reopened)

/-- Canonical `TimestampOfferOk` for standalone endpoint traces: no external
listener offer overrides TIME-WAIT row settings. -/
def TimestampOfferOk (a : Agreed) (tr : List (Entry Message)) (reopened : Bool) : Prop :=
  TimestampOfferOkWith (fun _ => []) a tr reopened

/-- Agreement on `staleOffer` at every `isTwSynDrop` index preserves
`TimestampOfferOkWith`. -/
theorem timestampOfferOkWith_congr {s₁ s₂ : Nat → List (Option Bool)}
    {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    (hagree : ∀ i x m, tr[i]? = some (.received x m) →
      isTwSynDrop a (proj (tr.take i)) x = true → s₁ i = s₂ i) :
    TimestampOfferOkWith s₁ a tr reopened ↔ TimestampOfferOkWith s₂ a tr reopened := by
  constructor <;> intro h <;> refine ⟨h.1, fun i x m hi hcond => ?_⟩
  · have h2 := h.2 i x m hi hcond
    by_cases hdrop : isTwSynDrop a (proj (tr.take i)) x = true
    · simp only [hdrop, ↓reduceIte, ← hagree i x m hi hdrop] at h2 ⊢; exact h2
    · simp only [hdrop, Bool.false_eq_true, ↓reduceIte] at h2 ⊢; exact h2
  · have h2 := h.2 i x m hi hcond
    by_cases hdrop : isTwSynDrop a (proj (tr.take i)) x = true
    · simp only [hdrop, ↓reduceIte, hagree i x m hi hdrop] at h2 ⊢; exact h2
    · simp only [hdrop, Bool.false_eq_true, ↓reduceIte] at h2 ⊢; exact h2

/-- When every supplied `staleOffer` element at `isTwSynDrop` arrivals is
`none` (e.g., no matching listener exists on the host),
`TimestampOfferOkWith staleOffer` is equivalent to canonical
`TimestampOfferOk`. -/
theorem timestampOfferOkWith_iff_of_all_none {s : Nat → List (Option Bool)}
    {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    (hnone : ∀ i x m, tr[i]? = some (.received x m) →
      isTwSynDrop a (proj (tr.take i)) x = true → ∀ o ∈ s i, o = none) :
    TimestampOfferOkWith s a tr reopened ↔ TimestampOfferOk a tr reopened := by
  constructor <;> intro h <;> refine ⟨h.1, fun i x m hi hcond => ?_⟩
  · have h2 := h.2 i x m hi hcond
    by_cases hdrop : isTwSynDrop a (proj (tr.take i)) x = true
    · simp only [hdrop, ↓reduceIte] at h2 ⊢
      cases hs : s i with
      | nil => rw [hs] at h2; exact h2
      | cons o os =>
        rw [hs] at h2
        have ho := h2 o List.mem_cons_self
        rw [hnone i x m hi hdrop o (by simp [hs])] at ho
        exact ho
    · simp only [hdrop, Bool.false_eq_true, ↓reduceIte] at h2 ⊢; exact h2
  · have h2 := h.2 i x m hi hcond
    by_cases hdrop : isTwSynDrop a (proj (tr.take i)) x = true
    · simp only [hdrop, ↓reduceIte] at h2 ⊢
      cases hs : s i with
      | nil => exact h2
      | cons o os =>
        intro o' ho'
        rw [hnone i x m hi hdrop o' (by rw [hs]; exact ho')]
        exact h2
    · simp only [hdrop, Bool.false_eq_true, ↓reduceIte] at h2 ⊢; exact h2

/-- An entry that is neither a <SYN,ACK> sent nor a segment arriving in
TIME-WAIT or answered with a `.start` reset under another setting keeps
`TimestampOfferOkWith`. -/
theorem timestampOfferOkWith_snoc {staleOffer : Nat → List (Option Bool)}
    {a : Agreed} {tr : List (Entry Message)} {r : Bool}
    {e : Entry Message} (he : ∀ x m, e = .sent x m → x.seg.isSynAck = false)
    (hr : ∀ x m, e = .received x m →
      (timeWait a (proj tr) = true ∨
        (phase a (proj tr) = .start ∧ x.seg.isInitialSyn = true ∧ x.d.action = .replyRst)) →
      if isTwSynDrop a (proj tr) x then
        match staleOffer tr.length with
        | [] => x.d.timestampOffer = tsOfferSetting a tr r
        | opts => ∀ o ∈ opts, x.d.timestampOffer = o.getD (tsOfferSetting a tr r)
      else x.d.timestampOffer = tsOfferSetting a tr r)
    (h : TimestampOfferOkWith staleOffer a tr r) :
    TimestampOfferOkWith staleOffer a (tr ++ [e]) r := by
  have hidx : ∀ k (y : Entry Message), (tr ++ [e])[k]? = some y →
      (k < tr.length ∧ tr[k]? = some y ∧ (tr ++ [e]).take k = tr.take k) ∨
        (k = tr.length ∧ y = e ∧ (tr ++ [e]).take k = tr) := by
    intro k y hk
    have hlt' := (List.getElem?_eq_some_iff.1 hk).1
    simp only [List.length_append, List.length_singleton] at hlt'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hlt' with h1 | h1
    · exact Or.inl ⟨h1, by rwa [List.getElem?_append_left h1] at hk,
        List.take_append_of_le_length (Nat.le_of_lt h1)⟩
    · subst h1
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at hk
      exact Or.inr ⟨rfl, hk.symm, by simp⟩
  refine ⟨fun j x m hj hsa hpass s hs => ?_, fun i x m hi htw => ?_⟩
  · rcases hidx j _ hj with ⟨_, hj', htake⟩ | ⟨_, hjx, _⟩
    · rw [htake] at hpass hs ⊢
      exact h.1 j x m hj' hsa hpass s hs
    · rw [he x m hjx.symm] at hsa
      cases hsa
  · rcases hidx i _ hi with ⟨_, hi', htake⟩ | ⟨rfl, hix, htake⟩
    · rw [htake] at htw ⊢
      exact h.2 i x m hi' htw
    · rw [htake] at htw ⊢
      exact hr x m hix.symm htw

/-- An entry that is neither a <SYN,ACK> sent nor a segment arriving in
TIME-WAIT or answered with a `.start` reset under another setting keeps
`TimestampOfferOk`. -/
theorem timestampOfferOk_snoc {a : Agreed} {tr : List (Entry Message)} {r : Bool}
    {e : Entry Message} (he : ∀ x m, e = .sent x m → x.seg.isSynAck = false)
    (hr : ∀ x m, e = .received x m →
      (timeWait a (proj tr) = true ∨
        (phase a (proj tr) = .start ∧ x.seg.isInitialSyn = true ∧ x.d.action = .replyRst)) →
      x.d.timestampOffer = tsOfferSetting a tr r)
    (h : TimestampOfferOk a tr r) : TimestampOfferOk a (tr ++ [e]) r :=
  timestampOfferOkWith_snoc he (fun x m hx htw => by simp [hr x m hx htw]) h

/-- Entries none of which is a <SYN,ACK> sent or a segment received keep
`TimestampOfferOkWith`. -/
theorem timestampOfferOkWith_append {staleOffer : Nat → List (Option Bool)}
    {a : Agreed} {tr : List (Entry Message)} {r : Bool}
    {es : List (Entry Message)}
    (hes : ∀ e ∈ es, (∀ x m, e = .sent x m → x.seg.isSynAck = false) ∧ ∀ x m, e ≠ .received x m)
    (h : TimestampOfferOkWith staleOffer a tr r) :
    TimestampOfferOkWith staleOffer a (tr ++ es) r := by
  induction es generalizing tr with
  | nil => simpa using h
  | cons e es ih =>
    rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp]
    exact ih (fun e' he' => hes e' (List.mem_cons_of_mem _ he'))
      (timestampOfferOkWith_snoc (hes e (by simp)).1
        (fun x m hx => absurd hx ((hes e (by simp)).2 x m)) h)

/-- Entries none of which is a <SYN,ACK> sent or a segment received keep
`TimestampOfferOk`. -/
theorem timestampOfferOk_append {a : Agreed} {tr : List (Entry Message)} {r : Bool}
    {es : List (Entry Message)}
    (hes : ∀ e ∈ es, (∀ x m, e = .sent x m → x.seg.isSynAck = false) ∧ ∀ x m, e ≠ .received x m)
    (h : TimestampOfferOk a tr r) : TimestampOfferOk a (tr ++ es) r :=
  timestampOfferOkWith_append hes h

/- RFC 9293 §3.8.3, verbatim:

  (d)  An application MUST (MUST-21) be able to set the value for R2
       for a particular connection.  For example, an interactive
       application might set R2 to "infinity", giving the user control
       over when to disconnect.
-/

/-- R2 for data in force (MUST-21). -/
def r2Now (cfg : EndpointConfig) (tr : List (Entry Message)) : Option Threshold :=
  (settingsNow cfg tr).r2

/- RFC 9293 §3.9.1.1, verbatim:

  The timeout, if present, permits the caller to set up a timeout for
  all data submitted to TCP.  If data is not successfully delivered to
  the destination within the timeout period, the TCP endpoint will
  abort the connection.  The present global default is five minutes.
-/

/-- The user timeout in force. -/
def userTimeoutNow (tr : List (Entry Message)) : Option Nat :=
  (Settings.read {} tr).userTimeout

/- RFC 9293 §3.8.4, verbatim:

  SND.NXT-1 and may or may not contain one garbage octet of data.  If
  keep-alives are included, the application MUST be able to turn them
  on or off for each TCP connection (MUST-24), and they MUST default to
  off (MUST-25).

  Keep-alive packets MUST only be sent when no sent data is
  outstanding, and no data or acknowledgment packets have been received
  for the connection within an interval (MUST-26).  This interval MUST
  be configurable (MUST-27) and MUST default to no less than two hours
  (MUST-28).
-/

/-- Keep-alives on and their interval (MUST-24, MUST-25, MUST-27): "they
MUST default to off (MUST-25)". -/
def keepAliveNow (cfg : EndpointConfig) (tr : List (Entry Message)) : Bool × Nat :=
  (settingsNow cfg tr).keepAlive

/- RFC 9293 §3.9.1.8, verbatim:

  However, an application program that does not want to receive such
  ERROR_REPORT calls SHOULD be able to effectively disable these calls
  (SHLD-20).
-/

/-- ERROR_REPORT calls on (SHLD-20). -/
def reportsOn (cfg : EndpointConfig) (tr : List (Entry Message)) : Bool :=
  (settingsNow cfg tr).reports

/- RFC 5961 §7, verbatim:

  1) The system administrator can configure the number of challenge
     ACKs that can be sent out in a given interval.  For example, in
     any 5 second window, no more than 10 challenge ACKs should be
     sent.

  2) The values for both the time and number of ACKs SHOULD be tunable
     by the system administrator to accommodate different perceived
     levels of threat and/or system resources.
-/

/-- The number of challenge ACKs that can be sent out in a given interval,
in force (RFC 5961 §7 item 1). -/
def challengeLimitNow (cfg : EndpointConfig) (tr : List (Entry Message)) : Nat :=
  (settingsNow cfg tr).challengeLimit

/-- That interval in ms, in force (RFC 5961 §7 item 2). -/
def challengeIntervalNow (cfg : EndpointConfig) (tr : List (Entry Message)) : Nat :=
  (settingsNow cfg tr).challengeIntervalMs

/- RFC 9293 §3.9.1.9, verbatim:

  The application layer MUST be able to specify the Differentiated
  Services field for segments that are sent on a connection (MUST-48).
  The Differentiated Services field includes the 6-bit Differentiated
  Services Codepoint (DSCP) value.  It is not required, but the
  application SHOULD be able to change the Differentiated Services
  field during the connection lifetime (SHLD-21).  TCP implementations
-/

def diffservNow (cfg : EndpointConfig) (tr : List (Entry Message)) : Nat :=
  (settingsNow cfg tr).diffserv

/- RFC 9293 §3.9.2, verbatim:

  Time to Live (TTL):  The TTL value used to send TCP segments MUST be
     configurable (MUST-49).
-/

def ttlNow (cfg : EndpointConfig) (tr : List (Entry Message)) : Nat :=
  (settingsNow cfg tr).ttl

/- RFC 9293 §3.9.2.1, verbatim:

  An application MUST be able to specify a source route when it
  actively opens a TCP connection (MUST-51), and this MUST take
  precedence over a source route received in a datagram (MUST-52).
-/

/-- The source route the application gave at its active OPEN (MUST-51). -/
def userRoute (tr : List (Entry Message)) : Option (List Nat) :=
  (lastCall tr fun | .openActive _ _ r => some r | _ => none).getD none

/- RFC 9293 §3.9.2.1, verbatim:

  When a TCP connection is OPENed passively and a packet arrives with a
  completed IP Source Route Option (containing a return route), TCP
  implementations MUST save the return route and use it for all
  segments sent on this connection (MUST-53).  If a different source
  route arrives in a later segment, the later definition SHOULD
  override the earlier one (SHLD-24).
-/

/-- The return routes received on processed non-RST segments, oldest first
(RFC 9293 §3.9.2.1 MUST-53, SHLD-24: rejected, dropped, or `<RST>` segments
must not inject or override the connection's return route). -/
def returnRoutes (tr : List (Entry Message)) : List (List Nat) :=
  tr.filterMap fun e => match e with
    | .received x _ =>
      if x.d.action == .process && !x.seg.header.flags.rst then x.arrival.returnRoute else none
    | _ => none

/-- The congestion state in force: the last record, a restart after idle
included. -/
def congestionNow (tr : List (Entry Message)) : Option CongestionVars :=
  (tr.reverse.filterMap fun e => match e with
    | .congestion _ c => some c
    | .idleRestart _ c => some c
    | _ => none).head?

/-- An internal/report bookkeeping entry that may occur in the immediate
reaction burst following an arrival, timer expiry, loss detection, or ICMP
event before any new wire segment, timer, loss, or user call occurs. -/
def Entry.isReaction {Message : Type} : Entry Message → Bool
  | .rtt _ _ | .congestion _ _ | .idleRestart _ _ | .report _ _ | .wire (.cwndReduced _) => true
  | _ => false

/-- Whether an entry is a `.congestion` record. -/
def Entry.isCongestion {Message : Type} : Entry Message → Bool
  | .congestion _ _ => true
  | _ => false

/-- Whether an entry is an `.rtt` measurement. -/
def Entry.isRtt {Message : Type} : Entry Message → Bool
  | .rtt _ _ => true
  | _ => false

/-- End index (exclusive) of the contiguous reaction burst immediately
following index `j`. -/
def reactionEnd {Message : Type} (tr : List (Entry Message)) (j : Nat) : Nat :=
  let rest := tr.drop (j + 1)
  j + 1 + (rest.takeWhile Entry.isReaction).length

/-- The index and entry of the non-reaction event immediately preceding any
trailing reaction entries in `pre`, if one exists. -/
def lastTrigger {Message : Type} (pre : List (Entry Message)) : Option (Nat × Entry Message) :=
  let n := (pre.reverse.takeWhile Entry.isReaction).length
  if n < pre.length then
    let j := pre.length - 1 - n
    pre[j]?.map (j, ·)
  else none

theorem lastTrigger_getElem? {tr : List (Entry Message)} {i : Nat} {e : Entry Message}
    (h : lastTrigger tr = some (i, e)) : tr[i]? = some e := by
  unfold lastTrigger at h
  dsimp only at h
  split at h
  · obtain ⟨entry, lookup, equal⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj equal
    exact lookup
  · cases h

theorem lastTrigger_of_getLast {Message : Type} {tr : List (Entry Message)} {e : Entry Message}
    (h : tr.getLast? = some e) (hnr : e.isReaction = false) :
    lastTrigger tr = some (tr.length - 1, e) := by
  obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.mp h
  unfold lastTrigger
  simp [hnr]

theorem lastTrigger_snoc_reaction (tr : List (Entry Message)) (e : Entry Message)
    (reaction : e.isReaction = true) :
    lastTrigger (tr ++ [e]) = lastTrigger tr := by
  unfold lastTrigger
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.takeWhile_cons, reaction, ↓reduceIte, List.length_cons, List.length_nil, List.length_append]
  set n := (tr.reverse.takeWhile Entry.isReaction).length
  by_cases before : n < tr.length
  · have after : n + 1 < tr.length + 1 := by omega
    have index : tr.length + 1 - 1 - (n + 1) = tr.length - 1 - n := by omega
    rw [ite_eq_left after, ite_eq_left before, index, List.getElem?_append_left (by omega)]
  · have after : ¬ n + 1 < tr.length + 1 := by omega
    rw [ite_eq_right after, ite_eq_right before]

/-! ## Sequence positions -/

/- RFC 9293 §3.4.3, verbatim:

  which data is new and which is old.  Remember that each segment is
  bound to as many consecutive sequence numbers as there are octets of
  data and SYN or FIN flags in the segment.
-/

/-- A sent segment occupies position `y`: its SYN, data octets and FIN
(RFC 9293 §3.4, "each segment is bound to as many consecutive sequence
numbers as there are octets of data and SYN or FIN flags in the segment"). -/
def occupies (s : Segment) (y : UInt32) : Bool := inRange32 s.header.seq s.segLen y

/-- Position `y` was sent and not yet acknowledged: SND.UNA =< y < SND.NXT. -/
def outstanding (st : SndState) (y : UInt32) : Bool :=
  st.iss.isSome && inRange32 st.una (st.nxt - st.una).toNat y

/-- A segment that counts as a transmission of the stream: not an <RST> and
not a keep-alive (§3.8.4: a keep-alive "generally contains SEG.SEQ =
SND.NXT-1", outside the stream). -/
def streamSend (a : Agreed) (p : List Event) (s : Segment) : Bool :=
  !s.header.flags.rst && !keepAliveForm (sndState a p) s

/-- The segment retransmits position `y`: it occupies a position already
sent and not yet acknowledged. -/
def retransmits (a : Agreed) (p : List Event) (s : Segment) (y : UInt32) : Bool :=
  streamSend a p s && occupies s y && outstanding (sndState a p) y

/-- A retransmission occupies a position already outstanding in the stream. -/
theorem retransmits_eq_true_iff (a : Agreed) (p : List Event) (s : Segment) (y : UInt32) :
    retransmits a p s y = true ↔
      streamSend a p s = true ∧ occupies s y = true ∧ outstanding (sndState a p) y = true := by
  simp only [retransmits, Bool.and_eq_true, and_assoc]

/-- The earliest position not yet acknowledged, SND.UNA, if anything is
outstanding. -/
def earliestOutstanding (a : Agreed) (p : List Event) : Option UInt32 :=
  let st := sndState a p
  if st.iss.isSome && st.una != st.nxt then some st.una else none

/- RFC 9293 §3.8.6.2.1, verbatim:

  The "usable window" is:

     U = SND.UNA + SND.WND - SND.NXT

  i.e., the offered window less the amount of data sent but not
  acknowledged.  If D is the amount of data queued in the sending TCP
  endpoint but not yet sent, then the following set of rules is
  recommended.
-/

/- RFC 9293 §3.9.1.2, verbatim:

  This call causes the data contained in the indicated user buffer to
  be sent on the indicated connection.
-/

/- RFC 9293 §3.9.1.2, verbatim:

  A more sophisticated
  implementation would return immediately to allow the process to run
  concurrently with network I/O, and, furthermore, to allow multiple
  SENDs to be in progress.  Multiple SENDs are served in first come,
  first served order, so the TCP endpoint will queue those it cannot
  service immediately.
-/

/-- The application's CLOSE call. -/
def Entry.closeCall : Entry Message → Bool
  | .user _ .close => true
  | _ => false

/-- The octets the application gave SEND, in the order of the calls: "Multiple
SENDs are served in first come, first served order" (§3.9.1.2). -/
def sendStream (tr : List (Entry Message)) : Bytes :=
  (tr.filterMap fun e => match e with
    | .user _ (.send d _ _) => some d
    | _ => none).flatten

/-- Data octets the application gave SEND (RFC 9293 §3.8.6.2.1, "D is the
amount of data queued in the sending TCP endpoint but not yet sent", is
these less the octets sent, `queued`). -/
def written (tr : List (Entry Message)) : Nat := (sendStream tr).length

/-- New data octets the segment sends: octets never sent before in this
sequence cycle. -/
def newOctets (a : Agreed) (p : List Event) (s : Segment) : Nat :=
  if streamSend a p s then
    ((List.range s.data.length).filter fun i => !sentBefore a p (s.firstDataSeq + UInt32.ofNat i)).length
  else 0

/-- New data octets sent in the log. -/
def sentNew (a : Agreed) (tr : List (Entry Message)) : Nat :=
  ((prefixes tr).map fun pe => match pe.2 with
    | .sent x _ => newOctets a (proj pe.1) x.seg
    | _ => 0).sum

def queued (a : Agreed) (tr : List (Entry Message)) : Nat := written tr - sentNew a tr

/-! ## RFC 6298: the retransmission timeout -/

/-- The RTO state: SRTT and RTTVAR once measured, RTO, the backoffs since the
last measurement, and whether the timer expired awaiting the ACK of a SYN
while RTO was under 3 seconds (§5.7). -/
structure RtoState where
  estimate : Option (Rat × Rat)
  rto : Rat
  backoffs : Nat
  shortSyn : Bool

/- RFC 6298 §2, verbatim:

  (2.4) Whenever RTO is computed, if it is less than 1 second, then the
        RTO SHOULD be rounded up to 1 second.
-/

/- RFC 6298 §2, verbatim:

  (2.5) A maximum value MAY be placed on RTO provided it is at least 60
        seconds.
-/

/-- §§2.4, 2.5: the floor and the optional maximum. -/
def RtoProfile.bound (p : RtoProfile) (d : Rat) : Rat :=
  match p.cap with
  | none => max p.floor d
  | some c => min c (max p.floor d)

/-- Our SYN is sent and not acknowledged. -/
def awaitingSynAck (a : Agreed) (p : List Event) : Bool :=
  (sndState a p).iss.isSome && !(sndState a p).synAcked

/- RFC 6298 §2, verbatim:

  2.  The Basic Algorithm

     To compute the current RTO, a TCP sender maintains two state
     variables, SRTT (smoothed round-trip time) and RTTVAR (round-trip
     time variation).  In addition, we assume a clock granularity of G
     seconds.

     The rules governing the computation of SRTT, RTTVAR, and RTO are as
     follows:

     (2.1) Until a round-trip time (RTT) measurement has been made for a
           segment sent between the sender and receiver, the sender SHOULD
           set RTO <- 1 second, though the "backing off" on repeated
           retransmission discussed in (5.5) still applies.

           Note that the previous version of this document used an initial
           RTO of 3 seconds [PA00].  A TCP implementation MAY still use
           this value (or any other value > 1 second).  This change in the
           lower bound on the initial RTO is discussed in further detail
           in Appendix A.

     (2.2) When the first RTT measurement R is made, the host MUST set

              SRTT <- R
              RTTVAR <- R/2
              RTO <- SRTT + max (G, K*RTTVAR)

           where K = 4.

     (2.3) When a subsequent RTT measurement R' is made, a host MUST set

              RTTVAR <- (1 - beta) * RTTVAR + beta * |SRTT - R'|
              SRTT <- (1 - alpha) * SRTT + alpha * R'

           The value of SRTT used in the update to RTTVAR is its value
           before updating SRTT itself using the second assignment.  That
           is, updating RTTVAR and SRTT MUST be computed in the above
           order.

           The above SHOULD be computed using alpha=1/8 and beta=1/4 (as
           suggested in [JK88]).

           After the computation, a host MUST update
           RTO <- SRTT + max (G, K*RTTVAR)

     (2.4) Whenever RTO is computed, if it is less than 1 second, then the
           RTO SHOULD be rounded up to 1 second.

           Traditionally, TCP implementations use coarse grain clocks to
           measure the RTT and trigger the RTO, which imposes a large
           minimum value on the RTO.  Research suggests that a large
           minimum RTO is needed to keep TCP conservative and avoid
           spurious retransmissions [AP99].  Therefore, this specification
           requires a large minimum RTO as a conservative approach, while

           at the same time acknowledging that at some future point,
           research may show that a smaller minimum RTO is acceptable or
           superior.

     (2.5) A maximum value MAY be placed on RTO provided it is at least 60
           seconds.
-/

/- RFC 6298 §4, verbatim:

  4.  Clock Granularity

     There is no requirement for the clock granularity G used for
     computing RTT measurements and the different state variables.
     However, if the K*RTTVAR term in the RTO calculation equals zero, the
     variance term MUST be rounded to G seconds (i.e., use the equation
     given in step 2.3).

         RTO <- SRTT + max (G, K*RTTVAR)

     Experience has shown that finer clock granularities (<= 100 msec)
     perform somewhat better than coarser granularities.

     Note that [Jac88] outlines several clever tricks that can be used to
     obtain better precision from coarse granularity timers.  These
     changes are widely implemented in current TCP implementations.
-/

/- RFC 6298 §5, verbatim:

  (5.5) The host MUST set RTO <- RTO * 2 ("back off the timer").  The
        maximum value discussed in (2.5) above may be used to provide
        an upper bound to this doubling operation.
-/

/- RFC 6298 §5, verbatim:

  (5.7) If the timer expires awaiting the ACK of a SYN segment and the
        TCP implementation is using an RTO less than 3 seconds, the RTO
        MUST be re-initialized to 3 seconds when data transmission
        begins (i.e., after the three-way handshake completes).
-/

/- RFC 6298 §5, verbatim:

  Note that after retransmitting, once a new RTT measurement is
  obtained (which can only happen when new data has been sent and
  acknowledged), the computations outlined in Section 2 are performed,
  including the computation of RTO, which may result in "collapsing"
  RTO back down after it has been subject to exponential back off (rule
  5.5).

  Note that a TCP implementation MAY clear SRTT and RTTVAR after
  backing off the timer multiple times as it is likely that the current
  SRTT and RTTVAR are bogus in this situation.  Once SRTT and RTTVAR
  are cleared, they should be initialized with the next RTT sample
  taken per (2.2) rather than using (2.3).
-/

/-- The first sequence-occupying segment of a stall that had to wait for
the layer below. Its start clock survives the eventual first send. -/
structure DeferredSend where
  time : Nat
  seq : UInt32
  syn : Bool
  probe : Option Nat

/-- The deferred start of the live stall, if each intervening observation
left the same position to be sent or acknowledged. -/
def deferredRtoOrigin (a : Agreed) (tr : List (Entry Message)) : Option DeferredSend :=
  (prefixes tr).foldl (fun previous (pre, e) =>
    let q := proj pre
    match e with
    | .lowerDeferred t seq syn =>
      if previous.isNone && (earliestOutstanding a q).isNone
      then some ⟨t, seq, syn, if zeroWindowRegime a q then some t else none⟩
      else previous
    | .wire (.closed _ _) => none
    | .received r _ =>
      let qAfter := proj (pre ++ [e])
      let before := earliestOutstanding a q
      if before.isSome && earliestOutstanding a qAfter != before then none
      else if r.seg.header.flags.ack && r.d.action == .process &&
          (zeroWindowRegime a q || zeroWindowRegime a qAfter) then
        if before.isSome then none
        else previous.map fun origin => { origin with time := r.t, probe := none }
      else previous
    | _ => previous) none

/-- The first segment waiting for its retransmission timer, including a
selected first segment that the layer below deferred. -/
def earliestRtoPosition (a : Agreed) (tr : List (Entry Message)) : Option UInt32 :=
  (earliestOutstanding a (proj tr)).or ((deferredRtoOrigin a tr).map (·.seq))

/-- One endpoint log entry's effect on the RTO state.

* RFC 6298 §2 (2.2): "When the first RTT measurement R is made, the host MUST
  set" `SRTT <- R`, `RTTVAR <- R/2`, and `RTO <- SRTT + max (G, K*RTTVAR)`
  where `K = 4`.
* RFC 6298 §2 (2.3): "When a subsequent RTT measurement R' is made, a host MUST
  set" `RTTVAR <- (1 - beta) * RTTVAR + beta * |SRTT - R'|` and `SRTT <- (1 -
  alpha) * SRTT + alpha * R'`. "The value of SRTT used in the update to RTTVAR
  is its value before updating SRTT itself using the second assignment."
  "After the computation, a host MUST update" `RTO <- SRTT + max (G, K*RTTVAR)` (RFC 6298 §2).
* RFC 6298 §4: "if the K*RTTVAR term in the RTO calculation equals zero, the variance
  term MUST be rounded to G seconds".
* §§2.4, 2.5: the floor and maximum (`RtoProfile.bound`).
* §5: "a TCP implementation MAY clear SRTT and RTTVAR after backing off the
  timer multiple times"; "Once SRTT and RTTVAR are cleared, they should be
  initialized with the next RTT sample taken per (2.2)".
* §5.2: "When all outstanding data has been acknowledged, turn off the
  retransmission timer."
* §5.5: "The host MUST set RTO <- RTO * 2 ("back off the timer"). The
  maximum value discussed in (2.5) above may be used to provide an upper
  bound to this doubling operation."
* §5.7: "If the timer expires awaiting the ACK of a SYN segment and the TCP
  implementation is using an RTO less than 3 seconds, the RTO MUST be
  re-initialized to 3 seconds when data transmission begins (i.e., after
  the three-way handshake completes)."

Because §5.2 turns off the retransmission timer when no data is outstanding,
§5.4–5.6 / §5.5 backoff applies only to expiry while
`earliestOutstanding.isSome`; an RFC 3168 §6.1.2 ECN pacing expiry with
nothing outstanding sends a new packet rather than a retransmission and does
not double RTO. -/
def rtoStep (p : RtoProfile) (a : Agreed) (st : RtoState) (pe : List (Entry Message) × Entry Message) : RtoState :=
  let st1 : RtoState := match pe.2 with
    | .rtt _ r =>
      let v : Rat := r
      let (s, var) := match st.estimate with
        | none => (v, v / 2)
        | some (s0, v0) => ((1 - p.alpha) * s0 + p.alpha * v, (1 - p.beta) * v0 + p.beta * max (s0 - v) (v - s0))
      { st with estimate := some (s, var), rto := p.bound (s + max p.granularity (4 * var)), backoffs := 0 }
    | .rttCleared _ => { st with estimate := none }
    | .timerExpired _ =>
      if (earliestRtoPosition a pe.1).isSome then
        { st with
          rto := (match p.cap with | none => 2 * st.rto | some c => min c (2 * st.rto))
          backoffs := st.backoffs + 1
          shortSyn := st.shortSyn || ((awaitingSynAck a (proj pe.1) ||
            (deferredRtoOrigin a pe.1).any (·.syn)) && decide (st.rto < 3000)) }
      else st
    | _ => st
  if st1.shortSyn && established a (proj (pe.1 ++ [pe.2])) && !established a (proj pe.1) then
    { st1 with rto := 3000, shortSyn := false }
  else st1

/-- The RTO state after the log. -/
def rtoAfter (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) : RtoState :=
  (prefixes tr).foldl (rtoStep p a) { estimate := none, rto := p.initial, backoffs := 0, shortSyn := false }

/-- Effective RTO after index `k` and its immediate reaction burst, so an
`.rtt` sample recorded after an advancing ACK updates the RTO used for
RFC 6298 §5.3 timer restart and RFC 3168 §6.1.2 ECN backoff. -/
def rtoAtReaction (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) (k : Nat) : Rat :=
  (rtoAfter p a (tr.take (reactionEnd tr k))).rto

/- RFC 6298 §5, verbatim:

  (5.1) Every time a packet containing data is sent (including a
        retransmission), if the timer is not running, start it running
        so that it will expire after RTO seconds (for the current value
        of RTO).

  (5.2) When all outstanding data has been acknowledged, turn off the
        retransmission timer.

  (5.3) When an ACK is received that acknowledges new data, restart the
        retransmission timer so that it will expire after RTO seconds
        (for the current value of RTO).
-/

/-- The re-initialisation of RFC 6298 §5, rule (5.7), happens at the received entry `e` after
`pre`: a short SYN timeout was recorded (`shortSyn`) and `e` completes the
handshake, which is `rtoStep`'s last clause ("the RTO MUST be re-initialized
to 3 seconds when data transmission begins (i.e., after the three-way
handshake completes)"). Only a received segment completes the handshake in a
log of entered segments (`ShapeOk`), and a received entry leaves `shortSyn` as
it was before `rtoStep`'s last clause. -/
def synRtoReinit (p : RtoProfile) (a : Agreed) (pre : List (Entry Message)) (e : Entry Message) : Bool :=
  (rtoAfter p a pre).shortSyn && established a (proj (pre ++ [e])) && !established a (proj pre)

theorem synRtoReinit_false_of_established {p : RtoProfile} {a : Agreed} {pre : List (Entry Message)}
    (e : Entry Message) (h : established a (proj pre) = true) : synRtoReinit p a pre e = false := by
  simp [synRtoReinit, h]

theorem synRtoReinit_false_of_unestablished {p : RtoProfile} {a : Agreed} {pre : List (Entry Message)}
    {e : Entry Message} (h : established a (proj (pre ++ [e])) = false) :
    synRtoReinit p a pre e = false := by
  simp [synRtoReinit, h]

theorem synRtoReinit_false_of_shortSyn {p : RtoProfile} {a : Agreed} {pre : List (Entry Message)}
    (e : Entry Message) (h : (rtoAfter p a pre).shortSyn = false) : synRtoReinit p a pre e = false := by
  simp [synRtoReinit, h]

/-- The time of the last transmission of position `y` and the effective RTO
governing its retransmission: initialized to the RTO in force at transmission,
and updated whenever a subsequent `.rtt` measurement updates RTO (RFC 6298
§§5, 5.3: accounts for both RTO collapse and RTO growth without conflating
§5.5's post-expiry backoff), and when §5.7 re-initializes the RTO at the
received segment that completes the handshake (`synRtoReinit`). The time of
the transmission is kept in both updates. -/
def lastSend (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) (y : UInt32) : Option (Nat × Rat) :=
  (prefixes tr).foldl (fun acc pe => match pe.2 with
    | .sent x _ =>
      if streamSend a (proj pe.1) x.seg && occupies x.seg y then some (x.t, (rtoAfter p a pe.1).rto) else acc
    | .rtt _ _ =>
      acc.map fun (t0, _) => (t0, (rtoAfter p a (pe.1 ++ [pe.2])).rto)
    | .received _ _ =>
      if synRtoReinit p a pe.1 pe.2 then
        acc.map fun (t0, _) => (t0, (rtoAfter p a (pe.1 ++ [pe.2])).rto)
      else acc
    | _ => acc) none

/- RFC 6298 §5, verbatim:

  Note that a TCP implementation MAY clear SRTT and RTTVAR after
  backing off the timer multiple times as it is likely that the current
  SRTT and RTTVAR are bogus in this situation.  Once SRTT and RTTVAR
  are cleared, they should be initialized with the next RTT sample
  taken per (2.2) rather than using (2.3).
-/

/-- RFC 6298 §5: "Clearing" SRTT and RTTVAR only "after backing off the timer
multiple times". -/
def RttClearOk (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .rttCleared _ => 2 ≤ (rtoAfter p a pe.1).backoffs
    | _ => True

/- RFC 5681 §2, verbatim:

  DUPLICATE ACKNOWLEDGMENT: An acknowledgment is considered a
     "duplicate" in the following algorithms when (a) the receiver of
     the ACK has outstanding data, (b) the incoming acknowledgment
     carries no data, (c) the SYN and FIN bits are both off, (d) the
     acknowledgment number is equal to the greatest acknowledgment
     received on the given connection (TCP.UNA from [RFC793]) and (e)
     the advertised window in the incoming acknowledgment equals the
     advertised window in the last incoming acknowledgment.

     Alternatively, a TCP that utilizes selective acknowledgments
     (SACKs) [RFC2018, RFC2883] can leverage the SACK information to
     determine when an incoming ACK is a "duplicate" (e.g., if the ACK
     contains previously unknown SACK information).
-/

/-- The duplicate ACKs received since the last ACK that moved SND.UNA,
newest last (RFC 5681 §2): "An acknowledgment is considered a "duplicate"
in the following algorithms when (a) the receiver of the ACK has
outstanding data, (b) the incoming acknowledgment carries no data, (c) the
SYN and FIN bits are both off, (d) the acknowledgment number is equal to the
greatest acknowledgment received on the given connection (TCP.UNA from
[RFC793]) and (e) the advertised window in the incoming acknowledgment
equals the advertised window in the last incoming acknowledgment." Our SYN
and FIN are not data: while our SYN is unacknowledged (`synAcked` false,
SND.UNA = ISS) the receiver has no outstanding data, so no ACK is a
duplicate. -/
def isDuplicateAck (a : Agreed) (p : List Event) (x : Rx) : Bool :=
  let st := sndState a p
  let lastWindow :=
    ((rxs p).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)).getLast?.map
      (·.seg.header.window)
  x.d.action == .process && x.seg.header.flags.ack && st.iss.isSome && st.synAcked &&
  st.una != st.nxt && x.seg.data.isEmpty && !x.seg.header.flags.syn && !x.seg.header.flags.fin &&
  x.seg.header.ack == st.una && lastWindow == some x.seg.header.window

/-- A processed ACK that moves SND.UNA: it "acknowledges new data". -/
def acksNew (a : Agreed) (p : List Event) (x : Rx) : Bool :=
  lt32 (sndState a p).una (sndState a (p ++ [.received x])).una

/- RFC 5681 §3.2, verbatim:

  The TCP sender SHOULD use the "fast retransmit" algorithm to detect
  and repair loss, based on incoming duplicate ACKs.  The fast
  retransmit algorithm uses the arrival of 3 duplicate ACKs (as defined
  in section 2, without any intervening ACKs which move SND.UNA) as an
  indication that a segment has been lost.  After receiving 3 duplicate
  ACKs, TCP performs a retransmission of what appears to be the missing
  segment, without waiting for the retransmission timer to expire.
-/

/-- The number of duplicate ACKs since the last ACK that moved SND.UNA or
the last retransmission timeout (RFC 5681 §§3.1, 3.2). -/
def dupAcks (a : Agreed) (tr : List (Entry Message)) : Nat :=
  (prefixes tr).foldl (fun n pe => match pe.2 with
    | .received x _ =>
      if acksNew a (proj pe.1) x then 0
      else if isDuplicateAck a (proj pe.1) x then n + 1 else n
    | .timerExpired _ => 0
    | _ => n) 0

/- RFC 5681 §3.2, verbatim:

  After the fast retransmit algorithm sends what appears to be the
  missing segment, the "fast recovery" algorithm governs the
  transmission of new data until a non-duplicate ACK arrives.  The
  reason for not performing slow start is that the receipt of the
  duplicate ACKs not only indicates that a segment has been lost, but
  also that segments are most likely leaving the network (although a
  massive segment duplication by the network can invalidate this
  conclusion).  In other words, since the receiver can only generate a
  duplicate ACK when a segment has arrived, that segment has left the
  network and is in the receiver's buffer, so we know it is no longer
  consuming network resources.  Furthermore, since the ACK "clock"
  [Jac88] is preserved, the TCP sender can continue to transmit new
  segments (although transmission must continue using a reduced cwnd,
  since loss is an indication of congestion).
-/

/- RFC 3042 §2, verbatim:

   The congestion window (cwnd) MUST NOT be changed when these new
   segments are transmitted.
-/

/-- The entries TCP makes that leave the congestion state as it was: the
segments it sends, its reports, RTT samples, the clearing of SRTT and
RTTVAR, and negative advice. RFC 5681 §3.2 step 3 has a segment sent
before cwnd is set ("The lost segment starting at SND.UNA MUST be
retransmitted and cwnd set to ssthresh plus 3*SMSS", RFC 5681 §3.2 step 3),
and RFC 3042 §2 has
segments sent on a duplicate ACK with cwnd unchanged ("The congestion
window (cwnd) MUST NOT be changed when these new segments are
transmitted"). -/
def Entry.congestionQuiet : Entry Message → Bool
  | .sent .. | .report .. | .rtt .. | .rttCleared _ | .negativeAdvice _ => true
  | _ => false

/-- What a congestion record after the log `tr` answers, with the log
before it: the last entry of `tr` that is not `Entry.congestionQuiet`. RFC
5681 ties each change of cwnd to its cause ("a TCP increments cwnd by at
most SMSS bytes for each ACK received that cumulatively acknowledges new
data", §3.1; "When the third duplicate ACK is received", §3.2; "When a TCP
sender detects segment loss using the retransmission timer", §3.1) and
places it nowhere among the rest of the response. A congestion record is
not quiet: a second record after one cause answers the first, not the
cause. -/
def lastCause (tr : List (Entry Message)) : Option (List (Entry Message) × Entry Message) :=
  match tr.reverse.dropWhile Entry.congestionQuiet with
  | e :: rest => some (rest.reverse, e)
  | [] => none

/- RFC 5681 §3.2, verbatim:

  4.  For each additional duplicate ACK received (after the third),
      cwnd MUST be incremented by SMSS.  This artificially inflates the
      congestion window in order to reflect the additional segment that
      has left the network.
-/

/- RFC 5681 §4.3, verbatim:

  A number of loss recovery algorithms that augment fast retransmit and
  fast recovery have been suggested by TCP researchers and specified in
  the RFC series.  While some of these algorithms are based on the TCP
  selective acknowledgment (SACK) option [RFC2018], such as [FF96],
  [MM96a], [MM96b], and [RFC3517], others do not require SACKs, such as
  [Hoe96], [FF96], and [RFC3782].  The non-SACK algorithms use "partial
  acknowledgments" (ACKs that cover previously unacknowledged data, but
  not all the data outstanding when loss was detected) to trigger
  retransmissions.  While this document does not standardize any of the
  specific algorithms that may improve fast retransmit/fast recovery,
  these enhanced algorithms are implicitly allowed, as long as they
  follow the general principles of the basic four algorithms outlined
  above.

  That is, when the first loss in a window of data is detected,
  ssthresh MUST be set to no more than the value given by equation (4).
  Second, until all lost segments in the window of data in question are
  repaired, the number of segments transmitted in each RTT MUST be no
  more than half the number of outstanding segments when the loss was
  detected.  Finally, after all loss in the given window of segments
  has been successfully retransmitted, cwnd MUST be set to no more than
  ssthresh and congestion avoidance MUST be used to further increase
  cwnd.  Loss in two successive windows of data, or the loss of a
  retransmission, should be taken as two indications of congestion and,
  therefore, cwnd (and ssthresh) MUST be lowered twice in this case.

  We RECOMMEND that TCP implementors employ some form of advanced loss
  recovery that can cope with multiple losses in a window of data.  The
  algorithms detailed in [RFC3782] and [RFC3517] conform to the general
  principles outlined above.  We note that while these are not the only
  two algorithms that conform to the above general principles these two
  algorithms have been vetted by the community and are currently on the
  Standards Track.
-/

/-- One loss recovery episode of RFC 5681 §4.3: SND.NXT when the loss was
detected (the end of "the window of data in question"), the number of
segments outstanding then, the FlightSize then, and the window of data
before it (the previous episode's end), for "Loss in two successive
windows of data". -/
structure LossEpisode where
  recover : UInt32
  segments : Nat
  flight : Nat

/-- The window of data immediately succeeding a completed loss recovery
episode (`[start, windowEnd)`), tracked for RFC 5681 §4.3 "Loss in two
successive windows of data". -/
structure PrevLossWindow where
  start : UInt32
  windowEnd : UInt32

/-- The segments outstanding: the distinct starting positions of stream
segments that still hold an outstanding position. -/
def outstandingSegments (a : Agreed) (tr : List (Entry Message)) : Nat :=
  let st := sndState a (proj tr)
  (((prefixes tr).filterMap fun pe => match pe.2 with
    | .sent x _ =>
      if streamSend a (proj pe.1) x.seg && (List.range x.seg.segLen).any
          (fun i => outstanding st (x.seg.header.seq + UInt32.ofNat i))
      then some x.seg.header.seq else none
    | _ => none).eraseDups).length

/-- If each of the outstanding segments covers at most `largest` octets,
their total coverage bounds the budget computed from the flight below the
budget computed from the count. -/
theorem recovery_budget_le_of_segment_coverage {flight count largest : Nat}
    (size : 0 < largest) (covered : flight ≤ count * largest) :
    max (((flight + largest - 1) / largest) / 2) 1 ≤ max (count / 2) 1 := by
  have beforeNext : flight + largest - 1 < (count + 1) * largest := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have segments : (flight + largest - 1) / largest ≤ count :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul size).2 beforeNext)
  exact max_le_max (Nat.div_le_div_right segments) (le_refl 1)

/-- The loss recovery episode running after the log, and the window of data
immediately succeeding the previous one (if not yet cleanly acknowledged).
An episode starts when a loss is detected outside one; it ends when an ACK
covers its `recover` point ("after all loss in the given window of segments
has been successfully retransmitted"), or when the retransmission timer
expires (the loss is then handled by §3.1). Outside an episode the previous
window grows to SND.NXT with a send that occupies sequence space while SND.UNA is at
the window's start. -/
def lossEpisode (a : Agreed) (tr : List (Entry Message)) : Option LossEpisode × Option PrevLossWindow :=
  (prefixes tr).foldl (fun acc pe => match pe.2 with
    | .lossDetected _ _ =>
      match acc.1 with
      | some _ => acc
      | none =>
        let st := sndState a (proj pe.1)
        (some { recover := st.nxt, segments := outstandingSegments a pe.1,
                flight := if st.iss.isSome then (st.nxt - st.una).toNat else 0 }, acc.2)
    | .sent x _ =>
      match acc.1, acc.2 with
      | none, some w =>
        if streamSend a (proj pe.1) x.seg then
          let afterSt := sndState a (proj (pe.1 ++ [pe.2]))
          if afterSt.una == w.start && decide (0 < x.seg.segLen) &&
              lt32 w.windowEnd afterSt.nxt then
            (none, some { w with windowEnd := afterSt.nxt })
          else acc
        else acc
      | _, _ => acc
    | .received x _ =>
      let afterSt := sndState a (proj (pe.1 ++ [pe.2]))
      match acc.1 with
      | some e =>
        if le32 e.recover afterSt.una && acksNew a (proj pe.1) x then
          if afterSt.una == afterSt.nxt then (none, none)
          else
            let endEst := afterSt.una + UInt32.ofNat (max e.flight 1)
            let wEnd := if lt32 endEst afterSt.nxt then afterSt.nxt else endEst
            (none, some { start := afterSt.una, windowEnd := wEnd })
        else acc
      | none =>
        match acc.2 with
        | some w =>
          if acksNew a (proj pe.1) x &&
              (le32 w.windowEnd afterSt.una || afterSt.una == afterSt.nxt)
          then (none, none)
          else acc
        | none => acc
    | .timerExpired _ =>
      let st := sndState a (proj pe.1)
      let prev := match acc.1 with
        | some e =>
          let endEst := st.nxt + UInt32.ofNat (max e.flight 1)
          some { start := e.recover, windowEnd := endEst }
        | none => acc.2
      (none, prev)
    | _ => acc) (none, none)

/-- The trace position of the loss detection that opened the active episode.
An identical recovery boundary and identical flight can arise again after a
timeout, so the episode's state cannot identify its opening. -/
def lossEpisodeStart (a : Agreed) (tr : List (Entry Message)) : Option Nat :=
  if (lossEpisode a tr).1.isSome then
    ((prefixes tr).filter fun pe =>
      match pe.2 with
      | .lossDetected _ _ => (lossEpisode a pe.1).1.isNone
      | _ => false).getLast?.map fun pe => pe.1.length
  else none

/-- The ACK that repairs the episode: it covers the recover point. -/
def repairs (a : Agreed) (tr : List (Entry Message)) (x : Rx) : Bool :=
  match (lossEpisode a tr).1 with
  | some e => le32 e.recover (sndState a (proj tr ++ [.received x])).una && acksNew a (proj tr) x
  | none => false

/-- Insert an interval `(lo, hi)` (`lo < hi`) into a sorted list of
discontiguous intervals, merging any overlapping or adjacent intervals. -/
def insertSackInterval (iv : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [iv]
  | h :: t =>
    if iv.2 < h.1 then iv :: h :: t
    else if h.2 < iv.1 then h :: insertSackInterval iv t
    else insertSackInterval (min iv.1 h.1, max iv.2 h.2) t

/-- Merge a list of `(lo, hi)` byte intervals into sorted discontiguous intervals. -/
def mergeSackIntervals (ivs : List (Nat × Nat)) : List (Nat × Nat) :=
  ivs.foldl (fun acc iv => insertSackInterval iv acc) []

/-- Both SYNs permit SACK for this connection. -/
def sackAgreed (p : List Event) : Bool :=
  (ourSyns p).any (·.hasSackPermitted) && (peerSyn p).any (·.seg.hasSackPermitted)

/-- One entry of `sackedBlocksSinceRto`. A retransmission timeout clears
the blocks (RFC 2018 §5.1: prior SACK information is ignored after RTO). A
processed ACK on a SACK connection adds its blocks that are valid against
the send state before it: above SND.UNA, nonempty, and ending at or before
SND.NXT (RFC 2018 §4, RFC 6675 §4: the scoreboard holds valid SACK
information only; a receiver cannot SACK unsent octets). Every processed ACK
then drops the blocks that end at or below the new SND.UNA, which the
cumulative ACK now covers. -/
def sackHistStep (a : Agreed) (acc : List SackBlock)
    (pe : List (Entry Message) × Entry Message) : List SackBlock :=
  match pe.2 with
  | .timerExpired _ => []
  | .received r _ =>
    if r.d.action == .process && r.seg.header.flags.ack then
      let st := sndState a (proj pe.1)
      let una := (sndState a (proj pe.1 ++ [.received r])).una
      let valid :=
        if sackAgreed (proj pe.1) then
          r.seg.sackValues.flatten.filter fun b =>
            lt32 st.una b.left && lt32 b.left b.right && lt32 st.una b.right &&
              le32 b.right st.nxt
        else []
      (acc ++ valid).filter fun b => lt32 una b.right
    else acc
  | _ => acc

/-- The valid SACK blocks received on processed ACKs since the last
retransmission timeout and not yet covered by the cumulative ACK
(`sackHistStep`). -/
def sackedBlocksSinceRto (a : Agreed) (tr : List (Entry Message)) : List SackBlock :=
  (prefixes tr).foldl (sackHistStep a) []

theorem sackedBlocksSinceRto_snoc (a : Agreed) (tr : List (Entry Message))
    (e : Entry Message) :
    sackedBlocksSinceRto a (tr ++ [e]) = sackHistStep a (sackedBlocksSinceRto a tr) (tr, e) := by
  unfold sackedBlocksSinceRto
  rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]

/- RFC 6675 §4, verbatim:

   IsLost (SeqNum):

      This routine returns whether the given sequence number is
      considered to be lost.  The routine returns true when either
      DupThresh discontiguous SACKed sequences have arrived above
      'SeqNum' or more than (DupThresh - 1) * SMSS bytes with sequence
      numbers greater than 'SeqNum' have been SACKed.  Otherwise, the
      routine returns false.
-/

/-- RFC 6675 §4 `IsLost(y)` with `DupThresh = 3`: either at least 3
discontiguous SACKed blocks above `y` have arrived since the last RTO, or
more than `2 * SMSS` SACKed bytes above `y` have arrived. -/
def sackIsLost (a : Agreed) (tr : List (Entry Message)) (y : UInt32) : Bool :=
  let st := sndState a (proj tr)
  if !outstanding st y then false
  else
    let smss := match congestionNow tr with
      | some c => c.smss
      | none => a.sendMss
    let blocks := (sackedBlocksSinceRto a tr).filterMap fun b =>
      if lt32 y b.left && lt32 b.left b.right && le32 b.right st.nxt then
        some ((b.left - y).toNat, (b.right - y).toNat)
      else none
    let merged := mergeSackIntervals blocks
    let totalBytes : Nat := (merged.map fun iv => iv.2 - iv.1).sum
    decide (3 ≤ merged.length) || (decide (0 < smss) && decide (2 * smss < totalBytes))

/- RFC 6675 §5.1, verbatim:

   If an RTO occurs during loss recovery as specified in this document,
   RecoveryPoint MUST be set to HighData.  Further, the new value of
   RecoveryPoint MUST be preserved and the loss recovery algorithm
   outlined in this document MUST be terminated.  In addition, a new
   recovery phase (as described in Section 5) MUST NOT be initiated
   until HighACK is greater than or equal to the new value of
   RecoveryPoint.
-/

/-- The post-RTO `RecoveryPoint` (`SND.NXT` at the latest retransmission
timeout with outstanding data), cleared once an advancing ACK brings
`SND.UNA` to or past it (RFC 6675 §5.1). -/
def rtoRecoveryPoint (a : Agreed) (tr : List (Entry Message)) : Option UInt32 :=
  (prefixes tr).foldl (fun acc pe => match pe.2 with
    | .timerExpired _ =>
      if (earliestOutstanding a (proj pe.1)).isSome then
        let nxt := (sndState a (proj pe.1)).nxt
        match acc with
        | none => some nxt
        | some rp => some (if lt32 rp nxt then nxt else rp)
      else acc
    | .received x _ =>
      match acc with
      | none => none
      | some rp =>
        let afterUna := (sndState a (proj (pe.1 ++ [pe.2]))).una
        if acksNew a (proj pe.1) x && le32 rp afterUna then none else acc
    | _ => acc) none

/-- The exclusive end of the sequence range protected by NewReno's
`recover` check. RFC 6582 section 3.2 initializes `recover` to ISS and
sets it to the highest sequence number transmitted on fast retransmit or
RTO (an RTO while the stall's first segment is held by the layer below
counts that segment as transmitted: the end is one past its first position). Eligibility requires the highest cumulatively acknowledged sequence
number to exceed `recover`, so an ACK exactly at this end leaves it blocked.
A loss detection that opens a recovery episode (a SACK loss entry, RFC 6675
section 5, or the fast retransmit that follows its own duplicate ACK) also
moves the end to SND.NXT, the episode's RecoveryPoint: one re-entry guard
for both recovery algorithms. A new SACK episode is still admitted once
SND.UNA reaches that point (`LossDetectedOk`), while NewReno entry stays
strict. -/
def newRenoRecoveryEnd (a : Agreed) (tr : List (Entry Message)) : Option UInt32 :=
  (prefixes tr).foldl (fun bound pe =>
    let q := proj pe.1
    let st := sndState a q
    match pe.2 with
    | .sent x _ =>
      if st.iss.isNone && x.seg.isSyn then some (x.seg.header.seq + 1) else bound
    | .timerExpired _ =>
      if (earliestOutstanding a q).isSome then some st.nxt
      else match deferredRtoOrigin a pe.1 with
        | some o => some (o.seq + 1)
        | none => bound
    | .received x _ =>
      if acksNew a q x then
        match bound with
        | some e =>
          if lt32 e (sndState a (q ++ [.received x])).una then none else bound
        | none => none
      else if bound.isNone && (lossEpisode a pe.1).1.isNone &&
          isDuplicateAck a q x && decide (dupAcks a pe.1 = 2) then
        some st.nxt
      else bound
    | .lossDetected _ _ =>
      if (lossEpisode a pe.1).1.isNone then some st.nxt else bound
    | _ => bound) none

/-- The duplicate ACK passes the RFC 6582 section 3.2 entry test. -/
def entersFastRecovery (a : Agreed) (tr : List (Entry Message)) (x : Rx) : Bool :=
  isDuplicateAck a (proj tr) x && decide (dupAcks a tr = 2) &&
    (lossEpisode a tr).1.isNone && (newRenoRecoveryEnd a tr).isNone

/-- A loss notification that answers a receive eligible for fast retransmit.
The time and first outstanding octet identify the same arrival. -/
def fastRetransmitLoss (a : Agreed) (tr : List (Entry Message))
    (t : Nat) (y : UInt32) : Bool :=
  match lastTrigger tr with
  | some (j, .received x _) =>
    let pre := tr.take j
    entersFastRecovery a pre x && (t == x.t) && (y == (sndState a (proj pre)).una)
  | _ => false

theorem fastRetransmitLoss_snoc_received (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) :
    fastRetransmitLoss a (tr ++ [.received x m]) x.t (sndState a (proj tr)).una =
      entersFastRecovery a tr x := by
  have trigger : lastTrigger (tr ++ [.received x m]) = some (tr.length, .received x m) := by
    simpa using lastTrigger_of_getLast (List.getLast?_concat (l := tr) (a := Entry.received x m)) rfl
  simp [fastRetransmitLoss, trigger]

theorem fastRetransmitLoss_snoc_reaction (a : Agreed) (tr : List (Entry Message))
    (e : Entry Message) (t : Nat) (y : UInt32) (reaction : e.isReaction = true) :
    fastRetransmitLoss a (tr ++ [e]) t y = fastRetransmitLoss a tr t y := by
  unfold fastRetransmitLoss
  rw [lastTrigger_snoc_reaction tr e reaction]
  split
  · rename_i j x m trigger
    have hj := (List.getElem?_eq_some_iff.mp (lastTrigger_getElem? trigger)).1
    rw [List.take_append_of_le_length (Nat.le_of_lt hj)]
  · rfl

/-- The arrival that a congestion record answers passed NewReno's test. -/
def fastRetransmitRecord (a : Agreed) (tr : List (Entry Message)) : Bool :=
  match lastTrigger tr with
  | some (j, .received x _) => entersFastRecovery a (tr.take j) x
  | some (j, .lossDetected t y) => fastRetransmitLoss a (tr.take j) t y
  | _ => false

theorem fastRetransmitRecord_snoc_reaction (a : Agreed) (tr : List (Entry Message))
    (e : Entry Message) (reaction : e.isReaction = true) :
    fastRetransmitRecord a (tr ++ [e]) = fastRetransmitRecord a tr := by
  unfold fastRetransmitRecord
  rw [lastTrigger_snoc_reaction tr e reaction]
  split
  · rename_i j x m last
    have before := (List.getElem?_eq_some_iff.mp (lastTrigger_getElem? last)).1
    rw [List.take_append_of_le_length (Nat.le_of_lt before)]
  · rename_i j t y last
    have before := (List.getElem?_eq_some_iff.mp (lastTrigger_getElem? last)).1
    rw [List.take_append_of_le_length (Nat.le_of_lt before)]
  · rfl

theorem fastRetransmitRecord_snoc_received (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) :
    fastRetransmitRecord a (tr ++ [.received x m]) = entersFastRecovery a tr x := by
  have hlt : lastTrigger (tr ++ [Entry.received x m]) = some (tr.length, .received x m) := by
    simpa using lastTrigger_of_getLast
      (List.getLast?_concat (l := tr) (a := Entry.received x m)) rfl
  unfold fastRetransmitRecord
  simp only [hlt, List.take_left']

/-- A congestion record starts fast recovery when it answers the receive
that passes NewReno's entry test. An intervening matching loss notification
still answers the same receive. An advancing ACK or RTO clears the latch. -/
def inRecovery (a : Agreed) (tr : List (Entry Message)) : Bool :=
  (prefixes tr).foldl (fun r pe => match pe.2 with
    | .received x _ => if acksNew a (proj pe.1) x then false else r
    | .timerExpired _ => false
    | .congestion _ _ => r || fastRetransmitRecord a pe.1
    | _ => r) false

/-- RFC 5681 §§3.1, 3.2, 4.3; RFC 6298 §5; RFC 6675 §§4, 5.1: every
`.lossDetected t y` entry must be backed by genuine loss evidence:
1. `y` is currently outstanding (`SND.UNA ≤ y < SND.NXT`).
2. Evidence exists for `y`: (a) at least 3 duplicate ACKs with `y = SND.UNA`
   (RFC 5681 §3.2), or (b) RFC 6675 §4 `IsLost(y)` from SACK blocks since the
   last RTO, or (c) a partial ACK inside an active loss recovery episode with
   `y = SND.UNA` (RFC 5681 §4.3).
3. After a retransmission timeout with outstanding data, no new loss episode
   may be initiated until `SND.UNA` reaches the RTO's `SND.NXT`
   (RFC 6675 §5.1). -/
def LossDetectedOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .lossDetected t y =>
      let p := proj pe.1
      let st := sndState a p
      outstanding st y = true ∧
      ((sackAgreed p = true ∧
          ((3 ≤ dupAcks a pe.1 ∧ y = st.una) ∨ sackIsLost a pe.1 y = true)) ∨
       (sackAgreed p = false ∧ fastRetransmitLoss a pe.1 t y = true) ∨
       ((lossEpisode a pe.1).1.isSome = true ∧ y = st.una ∧
         match lastTrigger pe.1 with
         | some (j, .received x _) => acksNew a (proj (pe.1.take j)) x = true
         | _ => false)) ∧
      ((lossEpisode a pe.1).1 = none → rtoRecoveryPoint a pe.1 = none)
    | _ => True

/-- Whether position `y` has already been retransmitted during the current
active loss recovery episode (so `RetransmitTimingOk`'s recovery exemption
applies only to the first retransmission of each position per episode,
RFC 6298 §5). -/
def episodeRetransmitted (a : Agreed) (tr : List (Entry Message)) (y : UInt32) : Bool :=
  (prefixes tr).foldl (fun done pe =>
    if (lossEpisode a pe.1).1.isNone then false
    else match pe.2 with
      | .sent z _ => done || retransmits a (proj pe.1) z.seg y
      | _ => done) false

/-- A retransmission made by a loss recovery algorithm during an episode of
RFC 5681 §4.3 (for example on a partial acknowledgment), "without waiting
for the retransmission timer to expire" (RFC 5681 §3.2) as fast retransmit does. -/
def recoveryRetransmit (a : Agreed) (tr : List (Entry Message)) : Bool :=
  (lossEpisode a tr).1.isSome

/- RFC 5681 §3.2, verbatim:

  3.  The lost segment starting at SND.UNA MUST be retransmitted and
      cwnd set to ssthresh plus 3*SMSS.  This artificially "inflates"
      the congestion window by the number of segments (three) that have
      left the network and which the receiver has buffered.
-/

/-- A fast retransmit (RFC 5681 §3.2 step 3): "The lost segment starting at
SND.UNA MUST be retransmitted", once fast recovery started, and only the
first such retransmission of the episode. -/
def fastRetransmit (a : Agreed) (tr : List (Entry Message)) (x : Tx) : Bool :=
  let p := proj tr
  inRecovery a tr && x.seg.firstDataSeq == (sndState a p).una &&
  !((prefixes tr).reverse.takeWhile (fun pe => match pe.2 with
      | .received r _ => !acksNew a (proj pe.1) r
      | _ => true)).any (fun pe => match pe.2 with
      | .sent y _ => (sndState a (proj pe.1)).una == y.seg.firstDataSeq && !y.seg.data.isEmpty &&
          retransmits a (proj pe.1) y.seg y.seg.firstDataSeq
      | _ => false)

/- RFC 6298 §5, verbatim:

  5.  Managing the RTO Timer

     An implementation MUST manage the retransmission timer(s) in such a
     way that a segment is never retransmitted too early, i.e., less than
     one RTO after the previous transmission of that segment.

     The following is the RECOMMENDED algorithm for managing the
     retransmission timer:

     (5.1) Every time a packet containing data is sent (including a
           retransmission), if the timer is not running, start it running
           so that it will expire after RTO seconds (for the current value
           of RTO).

     (5.2) When all outstanding data has been acknowledged, turn off the
           retransmission timer.

     (5.3) When an ACK is received that acknowledges new data, restart the
           retransmission timer so that it will expire after RTO seconds
           (for the current value of RTO).

     When the retransmission timer expires, do the following:

     (5.4) Retransmit the earliest segment that has not been acknowledged
           by the TCP receiver.

     (5.5) The host MUST set RTO <- RTO * 2 ("back off the timer").  The
           maximum value discussed in (2.5) above may be used to provide
           an upper bound to this doubling operation.

     (5.6) Start the retransmission timer, such that it expires after RTO
           seconds (for the value of RTO after the doubling operation
           outlined in 5.5).

     (5.7) If the timer expires awaiting the ACK of a SYN segment and the
           TCP implementation is using an RTO less than 3 seconds, the RTO
           MUST be re-initialized to 3 seconds when data transmission
           begins (i.e., after the three-way handshake completes).

           This represents a change from the previous version of this
           document [PA00] and is discussed in Appendix A.

     Note that after retransmitting, once a new RTT measurement is
     obtained (which can only happen when new data has been sent and
     acknowledged), the computations outlined in Section 2 are performed,
     including the computation of RTO, which may result in "collapsing"
     RTO back down after it has been subject to exponential back off (rule
     5.5).

     Note that a TCP implementation MAY clear SRTT and RTTVAR after
     backing off the timer multiple times as it is likely that the current
     SRTT and RTTVAR are bogus in this situation.  Once SRTT and RTTVAR
     are cleared, they should be initialized with the next RTT sample
     taken per (2.2) rather than using (2.3).
-/

/- RFC 9293 §3.8.1, verbatim:

  The RTO MUST be computed according to the algorithm in [10],
  including Karn's algorithm for taking RTT samples (MUST-18).
-/

/- RFC 6675 §4, verbatim:

   NextSeg ():

      This routine uses the scoreboard data structure maintained by the
      Update() function to determine what to transmit based on the SACK
      information that has arrived from the data receiver (and hence
      been marked in the scoreboard).  NextSeg () MUST return the
      sequence number range of the next segment that is to be
      transmitted, per the following rules:

      (1) If there exists a smallest unSACKed sequence number 'S2' that
          meets the following three criteria for determining loss, the
          sequence range of one segment of up to SMSS octets starting
          with S2 MUST be returned.
-/

/- RFC 1191 §6.4, verbatim:

   Alternatively, the retransmission could be done in immediate response
   to a notification that the Path MTU has changed, but only for the
   specific connection specified by the Datagram Too Big message.  The
   datagram size used in the retransmission should, of course, be no
   larger than the new PMTU.

          Note: One MUST not retransmit in response to every Datagram
          Too Big message, since a burst of several oversized segments
          will give rise to several such messages and hence several
          retransmissions of the same data.  If the new estimated PMTU
          is still wrong, the process repeats, and there is an
          exponential growth in the number of superfluous segments sent!

          This means that the TCP layer must be able to recognize when a
          Datagram Too Big notification actually decreases the PMTU that
          it has already used to send a datagram on the given
          connection, and should ignore any other notifications.
-/

/-- The last transmission of position `y` in the stream, if any. -/
def lastTxOf (a : Agreed) (tr : List (Entry Message)) (y : UInt32) : Option Tx :=
  (prefixes tr).foldl (fun acc pe => match pe.2 with
    | .sent x _ => if streamSend a (proj pe.1) x.seg && occupies x.seg y then some x else acc
    | _ => acc) none

/-- A path-MTU retry can use a position that was outstanding at the
reduction and whose last transmission before that cut exceeded the new limit. -/
structure PathMtuRetryCut (a : Agreed) (beforeCut : List (Entry Message))
    (y : UInt32) (limit : Nat) : Prop where
  outstandingAtCut : outstanding (sndState a (proj beforeCut)) y = true
  oversizedBeforeCut : ∃ s, lastTxOf a beforeCut y = some s ∧ limit < s.bytes.length + s.loc.ipOptionSize

/-- RFC 6298 §5: "An implementation MUST manage the retransmission timer(s)
in such a way that a segment is never retransmitted too early, i.e., less
than one RTO after the previous transmission of that segment."

Every retransmitted position of a sent segment was last transmitted at
least one RTO before, the RTO in force at that transmission (the timer of
§5.1 "will expire after RTO seconds (for the current value of RTO)"). A fast
retransmit (RFC 5681 §3.2) is "without waiting for the retransmission timer
to expire", and so is the first retransmission of each position `y` during an
evidence-backed loss recovery episode of §4.3 (`(lossEpisode a pe.1).1.isSome
∧ episodeRetransmitted a pe.1 y = false`) when loss evidence exists for it:
either RFC 6675 §4 `sackIsLost a pe.1 y = true`, or the segment starts at
`SND.UNA` after 3 duplicate ACKs, or
on the evidence that opened the current episode: RFC 6675 §5 step (4.3),
"Retransmit the first data segment presumed dropped -- the segment starting
with sequence number HighACK + 1", is decided when recovery is entered, so
the `.lossDetected` entry that opened the episode (open ever since) found
`sackIsLost` of `SND.UNA`, and `SND.UNA` has not moved since.

RFC 6582 §3.2 step 3: "If this ACK does *not* acknowledge all of the data up
to and including recover, then this is a partial ACK. In this case,
retransmit the first unacknowledged segment." Every partial ACK asks for
that retransmission, whatever was retransmitted before it. So a segment
that starts at `SND.UNA`, while the episode is open and an ACK received in
it moved `SND.UNA` to where it is, may be retransmitted at once when no
position it retransmits was retransmitted since that ACK (the fast
retransmit can have carried our FIN, and a partial ACK that stops at the
FIN then asks for the FIN again).
Any other retransmission of the same position `y` in the same episode,
or any retransmission without loss evidence outside fast recovery (other than
a zero-window probe), requires at least one RTO and an intervening
`timerExpired`, so the backoff of §5.5 applies to it.

RFC 1191 §6.4: "the retransmission could be done in immediate response to a
notification that the Path MTU has changed, but only for the specific
connection specified by the Datagram Too Big message", and "One MUST not
retransmit in response to every Datagram Too Big message ... the TCP layer
must be able to recognize when a Datagram Too Big notification actually
decreases the PMTU that it has already used to send a datagram on the given
connection". So a position may also be retransmitted at once in the
response to a path-MTU reduction of this connection (`.pathMtuReduced`, IP's
validated Packet Too Big) that is below the size of the position's last
transmission. That transmission then fits the new limit (`SendOk`: "no
larger than the new PMTU"), so a later notice of the same or a larger size
allows no second immediate retransmission of it.

RFC 9293 §3.5, simultaneous initiation (Figure 7): "2. SYN-SENT -->
<SEQ=100><CTL=SYN> ... 3. SYN-RECEIVED <-- <SEQ=300><CTL=SYN> <-- SYN-SENT ... 5.
SYN-RECEIVED --> <SEQ=100><ACK=301><CTL=SYN,ACK> ...". RFC 9293 §3.10.7.3 (SYN-SENT
STATE, fourth, the SYN bit): "Otherwise, enter SYN-RECEIVED, form a SYN,ACK
segment <SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK> ... and send it." That <SYN,ACK> goes at
ISS while our SYN at ISS is still outstanding, so it retransmits ISS at once, with
no loss evidence and no timer. So the first <SYN,ACK> this side sends may also
retransmit its ISS at once.

A passive open in SYN-RECEIVED that gets the peer's SYN again at IRS answers it with
its <SYN,ACK> again (`passiveSynRetry`, which makes the log owe `.synAck`): the
peer's SYN shows that our <SYN,ACK> did not arrive. So a <SYN,ACK> the log owes may
also resend ISS at once. Any other later <SYN,ACK> resending ISS needs the timer.

RFC 5681 §3.1: after a retransmission timeout the sender is in slow start
from one segment and sends again what it had sent from SND.UNA on ("go-back-N",
RFC 6582 §4: "after a retransmit timeout, the TCP data sender retransmits
three consecutive packets that have already been received by the data
receiver"). So a position that was outstanding
when a retransmission timer expired with data outstanding, and has not been
sent since, may be sent again once, whenever the window lets it, even before
its own last transmission plus RTO. -/
def RetransmitTimingOk (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x _ =>
      let q := proj pe.1
      fastRetransmit a pe.1 x = false →
      ∀ y, retransmits a q x.seg y = true →
        ((lossEpisode a pe.1).1.isSome = true ∧
          ((episodeRetransmitted a pe.1 y = false ∧
            (sackIsLost a pe.1 y = true ∨
             (x.seg.firstDataSeq = (sndState a q).una ∧
               (3 ≤ dupAcks a pe.1 ∨
                ∃ k t z, k < pe.1.length ∧ pe.1[k]? = some (.lossDetected t z) ∧
                  (lossEpisode a (pe.1.take k)).1.isNone = true ∧
                  (∀ j, k < j → j ≤ pe.1.length → (lossEpisode a (pe.1.take j)).1.isSome = true) ∧
                  sackIsLost a (pe.1.take k) (sndState a q).una = true ∧
                  (sndState a (proj (pe.1.take k))).una = (sndState a q).una)))) ∨
           (x.seg.firstDataSeq = (sndState a q).una ∧
             ∃ j r m', j < pe.1.length ∧ pe.1[j]? = some (.received r m') ∧
               (lossEpisode a (pe.1.take j)).1.isSome = true ∧
               acksNew a (proj (pe.1.take j)) r = true ∧
               (sndState a (proj (pe.1.take (j + 1)))).una = (sndState a q).una ∧
               ∀ i s n, j < i → i < pe.1.length → pe.1[i]? = some (.sent s n) →
                 retransmits a (proj (pe.1.take i)) s.seg y = false))) ∨
        (∃ t0 r0, lastSend p a pe.1 y = some (t0, r0) ∧ (t0 : Rat) + r0 ≤ x.t ∧
          (isProbe a q x.seg = false →
            ∃ k e, k < pe.1.length ∧ pe.1[k]? = some e ∧ t0 ≤ e.time ∧
              (match e with | .timerExpired _ => True | _ => False) ∧
              ∀ j, k < j → j < pe.1.length → ∀ s m, pe.1[j]? = some (.sent s m) →
                occupies s.seg y = false ∨ streamSend a (proj (pe.1.take j)) s.seg = false)) ∨
        (∃ j t n, pe.1[j]? = some (.wire (.pathMtuReduced t n)) ∧ inResponse pe.1 j pe.1.length = true ∧
          ∃ s, lastTxOf a pe.1 y = some s ∧ n < s.bytes.length + s.loc.ipOptionSize) ∨
        (x.seg.isSynAck = true ∧ (sndState a q).iss = some y ∧ (ourSyns q).any (·.isSynAck) = false) ∨
        (x.seg.isSynAck = true ∧ (sndState a q).iss = some y ∧ Reply.synAck ∈ owedReplies a q) ∨
        (∃ k t, k < pe.1.length ∧ pe.1[k]? = some (.timerExpired t) ∧
          earliestOutstanding a (proj (pe.1.take k)) ≠ none ∧
          outstanding (sndState a (proj (pe.1.take k))) y = true ∧
          ∀ j, k < j → j < pe.1.length → ∀ s m', pe.1[j]? = some (.sent s m') →
            occupies s.seg y = false ∨ streamSend a (proj (pe.1.take j)) s.seg = false)
    | _ => True

/-- Timing of a retransmission at the next send. -/
def RetransmitTimingAtSend {M : Type} (rto : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (x : Tx) (delayedPathMtuRetry : Bool := false) : Prop :=
  let q := proj tr
  fastRetransmit a tr x = false →
  ∀ y, retransmits a q x.seg y = true →
    ((lossEpisode a tr).1.isSome = true ∧
      ((episodeRetransmitted a tr y = false ∧
        (sackIsLost a tr y = true ∨
         (x.seg.firstDataSeq = (sndState a q).una ∧
           (3 ≤ dupAcks a tr ∨
            ∃ k t z, k < tr.length ∧ tr[k]? = some (.lossDetected t z) ∧
              (lossEpisode a (tr.take k)).1.isNone = true ∧
              (∀ j, k < j → j ≤ tr.length → (lossEpisode a (tr.take j)).1.isSome = true) ∧
              sackIsLost a (tr.take k) (sndState a q).una = true ∧
              (sndState a (proj (tr.take k))).una = (sndState a q).una)))) ∨
       (x.seg.firstDataSeq = (sndState a q).una ∧
         ∃ j r m', j < tr.length ∧ tr[j]? = some (.received r m') ∧
           (lossEpisode a (tr.take j)).1.isSome = true ∧
           acksNew a (proj (tr.take j)) r = true ∧
           (sndState a (proj (tr.take (j + 1)))).una = (sndState a q).una ∧
           ∀ i s n, j < i → i < tr.length → tr[i]? = some (.sent s n) →
             retransmits a (proj (tr.take i)) s.seg y = false))) ∨
    (∃ t0 r0, lastSend rto a tr y = some (t0, r0) ∧ (t0 : Rat) + r0 ≤ x.t ∧
      (isProbe a q x.seg = false →
        ∃ k e, k < tr.length ∧ tr[k]? = some e ∧ t0 ≤ e.time ∧
          (match e with | .timerExpired _ => True | _ => False) ∧
          ∀ j, k < j → j < tr.length → ∀ s m', tr[j]? = some (.sent s m') →
            occupies s.seg y = false ∨ streamSend a (proj (tr.take j)) s.seg = false)) ∨
    (∃ j t n, tr[j]? = some (.wire (.pathMtuReduced t n)) ∧
      (if delayedPathMtuRetry then
        PathMtuRetryCut a (tr.take j) y n ∧
        (inResponse tr j tr.length = true ∨
          (j < tr.length ∧
            ∀ k t' n', j < k → k < tr.length → tr[k]? ≠ some (.wire (.pathMtuConfirmed t' n')))) ∧
        (∀ k z m, j < k → k < tr.length → tr[k]? = some (.sent z m) →
          streamSend a (proj (tr.take k)) z.seg = true → occupies z.seg y = false)
      else
        inResponse tr j tr.length = true ∧
        ∃ s, lastTxOf a tr y = some s ∧ n < s.bytes.length + s.loc.ipOptionSize)) ∨
    (x.seg.isSynAck = true ∧ (sndState a q).iss = some y ∧ (ourSyns q).any (·.isSynAck) = false) ∨
    (x.seg.isSynAck = true ∧ (sndState a q).iss = some y ∧ Reply.synAck ∈ owedReplies a q) ∨
    (∃ k t, k < tr.length ∧ tr[k]? = some (.timerExpired t) ∧
      earliestOutstanding a (proj (tr.take k)) ≠ none ∧
      outstanding (sndState a (proj (tr.take k))) y = true ∧
      ∀ j, k < j → j < tr.length → ∀ s m', tr[j]? = some (.sent s m') →
        occupies s.seg y = false ∨ streamSend a (proj (tr.take j)) s.seg = false)

/-- Retransmission timing with the selected path-MTU retry rule. Enabling the
profile requires the position to have been outstanding in an oversized packet
at the cut. A later stream transmission of that position uses up the evidence. -/
def RetransmitTimingOkFor (p : RtoProfile) (a : Agreed) (tr : List (Entry Message))
    (delayedPathMtuRetry : Bool) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x _ => RetransmitTimingAtSend p a pe.1 x delayedPathMtuRetry
    | _ => True

theorem retransmitTimingOkFor_default (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) :
    RetransmitTimingOkFor p a tr false ↔ RetransmitTimingOk p a tr :=
  Iff.rfl

/-- A log with no path-MTU reduction has no entry at any index that is one;
the RFC 1191 §6.4 branch of `RetransmitTimingOk` is then closed. -/
theorem getElem?_ne_pathMtuReduced {tr : List (Entry Message)}
    (h : tr.all (fun e => match e with | .wire (.pathMtuReduced _ _) => false | _ => true) = true)
    (j t n : Nat) : tr[j]? ≠ some (.wire (.pathMtuReduced t n)) := by
  intro hj
  have hm := List.all_eq_true.1 h _ (List.mem_of_getElem? hj)
  simp at hm

/-- A log with no retransmission-timer expiry has no entry at any index that is one;
the go-back-N branch of `RetransmitTimingOk` is then closed. -/
theorem getElem?_ne_timerExpired {tr : List (Entry Message)}
    (h : tr.all (fun e => match e with | .timerExpired _ => false | _ => true) = true)
    (j t : Nat) : tr[j]? ≠ some (.timerExpired t) := by
  intro hj
  have hm := List.all_eq_true.1 h _ (List.mem_of_getElem? hj)
  simp at hm

/- RFC 2018 §5.1, verbatim:

  The use of time-outs as a fall-back mechanism for detecting dropped
  packets is unchanged by the SACK option.  Because the data receiver
  is allowed to discard SACKed data, when a retransmit timeout occurs
  the data sender MUST ignore prior SACK information in determining
  which data to retransmit.
-/

/- RFC 6298 §5, verbatim:

  (5.4) Retransmit the earliest segment that has not been acknowledged
        by the TCP receiver.
-/

/-- RFC 2018 §5.1: "when a retransmit timeout occurs the data sender MUST
ignore prior SACK information in determining which data to retransmit":
after a timeout with outstanding data on a connection where prior SACK
information arrived, until `SND.UNA` reaches the expiry's `SND.NXT` (or a
fresh post-timeout SACK arrives, RFC 6675 §5.1), every retransmitted data
segment must not skip over any un-retransmitted sequence position between
`SND.UNA` and `SEG.SEQ`. -/
def TimeoutResendOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i j t, i < j → tr[i]? = some (.timerExpired t) →
    earliestOutstanding a (proj (tr.take i)) ≠ none →
    let nxt₀ := (sndState a (proj (tr.take i))).nxt
    ∀ x m, tr[j]? = some (.sent x m) →
      (rxs (proj (tr.take i))).any (fun r => !r.seg.sackValues.isEmpty) = true →
      (∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
        r.d.action = .process → r.seg.sackValues = []) →
      lt32 (sndState a (proj (tr.take j))).una nxt₀ = true →
      x.seg.data ≠ [] →
      retransmits a (proj (tr.take j)) x.seg x.seg.firstDataSeq = true →
      ∀ z, inRange32 (sndState a (proj (tr.take j))).una
        (x.seg.firstDataSeq - (sndState a (proj (tr.take j))).una).toNat z = true →
        ∃ k y n, i < k ∧ k < j ∧ tr[k]? = some (.sent y n) ∧
          streamSend a (proj (tr.take k)) y.seg = true ∧ occupies y.seg z = true

/- RFC 6298 §3, verbatim:

  TCP MUST use Karn's algorithm [KP87] for taking RTT samples.  That
  is, RTT samples MUST NOT be made using segments that were
  retransmitted (and thus for which it is ambiguous whether the reply
  was for the first instance of the packet or a later instance).  The
  only case when TCP can safely take RTT samples from retransmitted
  segments is when the TCP timestamp option [JBB92] is employed, since
  the timestamp option removes the ambiguity regarding which instance
  of the data segment triggered the acknowledgment.
-/

/-- A sent segment whose positions were sent once only within the current
outstanding flight: no other transmission occurred while any occupied
position stayed continuously outstanding (RFC 6298 §3, Karn's algorithm).
Earlier transmissions from a prior 4 GiB sequence cycle that were already
acknowledged do not disqualify a fresh transmission. -/
def sentOnce (a : Agreed) (tr : List (Entry Message)) (i : Nat) (s : Tx) : Prop :=
  ∀ j, j < tr.length → j ≠ i → ∀ z m, tr[j]? = some (.sent z m) →
    streamSend a (proj (tr.take j)) z.seg = true →
    ∀ y, occupies s.seg y = true →
      (∀ l, min i j < l → l ≤ max i j → outstanding (sndState a (proj (tr.take l))) y = true) →
      occupies z.seg y = false

/- RFC 6298 §3, verbatim:

  3.  Taking RTT Samples

     TCP MUST use Karn's algorithm [KP87] for taking RTT samples.  That
     is, RTT samples MUST NOT be made using segments that were
     retransmitted (and thus for which it is ambiguous whether the reply
     was for the first instance of the packet or a later instance).  The
     only case when TCP can safely take RTT samples from retransmitted
     segments is when the TCP timestamp option [JBB92] is employed, since
     the timestamp option removes the ambiguity regarding which instance
     of the data segment triggered the acknowledgment.

     Traditionally, TCP implementations have taken one RTT measurement at
     a time (typically, once per RTT).  However, when using the timestamp
     option, each ACK can be used as an RTT sample.  RFC 1323 [JBB92]
     suggests that TCP connections utilizing large congestion windows
     should take many RTT samples per window of data to avoid aliasing
     effects in the estimated RTT.  A TCP implementation MUST take at
     least one RTT measurement per RTT (unless that is not possible per
     Karn's algorithm).

     For fairly modest congestion window sizes, research suggests that
     timing each segment does not lead to a better RTT estimator [AP99].
     Additionally, when multiple samples are taken per RTT, the alpha and
     beta defined in Section 2 may keep an inadequate RTT history.  A
     method for changing these constants is currently an open research
     question.
-/

/- RFC 9293 §3.8.1, verbatim:

  The RTO MUST be computed according to the algorithm in [10],
  including Karn's algorithm for taking RTT samples (MUST-18).
-/

/- RFC 7323 §4.1, verbatim:

   These TSval values are echoed in TSecr values in the reverse
   direction.  The difference between a received TSecr value and the
   current timestamp clock value provides an RTT measurement.
-/

/-- RFC 6298 §3: "TCP MUST use Karn's algorithm [KP87] for taking RTT
samples. That is, RTT samples MUST NOT be made using segments that were
retransmitted (and thus for which it is ambiguous whether the reply was for
the first instance of the packet or a later instance). The only case when
TCP can safely take RTT samples from retransmitted segments is when the TCP
timestamp option [JBB92] is employed, since the timestamp option removes
the ambiguity regarding which instance of the data segment triggered the
acknowledgment" (RFC 6298 §3). RFC 9293 §3.8.1: "The RTO MUST be computed according to
the algorithm in [10], including Karn's algorithm for taking RTT samples
(MUST-18)."

RFC 7323 §4.1: "The difference between a received TSecr value and the
current timestamp clock value provides an RTT measurement." Its event
summary (Appendix D) uses Snd.TSclock - SEG.TSecr, and §5.2 orders timestamp
values like sequence numbers, within 2^31 in unsigned 32-bit arithmetic.

A measurement R occurs in the immediate reaction burst after an arriving ACK
of new data (at most once per arriving ACK), and is either:
- Without Timestamps (Karn): `x.t - s.t` for a newly acknowledged stream
  segment `s` sent once, OR
- With Timestamps (`tsOkNow = true` over the log through the ACK, as
  `RttmOk` reads it, RFC 7323 §4.1): the arrival's own timestamp sample
  `x.d.rttSampleTicks`, which `RttmOk` (in `RecvOk`) makes the current
  timestamp clock less the TSecr of a received TSopt on an ACK that advances
  SND.UNA, with the echo not after the clock (its age below 2^31). The echoed
  value need not be one this end sent. A <SYN,ACK> carrying TSopt agrees
  Timestamps itself (§3.2), and its TSecr measures our SYN's RTT, a
  retransmitted SYN's included. -/
def RttSamplesOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ k t r, tr[k]? = some (.rtt t r) →
    ∃ j x m, j < k ∧ lastTrigger (tr.take k) = some (j, .received x m) ∧
      !((tr.take k).drop (j + 1)).any Entry.isRtt = true ∧
      let p := proj (tr.take j)
      acksNew a p x = true ∧
      ((∃ i s n, i < j ∧ tr[i]? = some (.sent s n) ∧ streamSend a (proj (tr.take i)) s.seg = true ∧
          (∃ y, occupies s.seg y = true ∧ outstanding (sndState a p) y = true ∧
            lt32 y (sndState a (p ++ [.received x])).una = true) ∧
          r = x.t - s.t ∧ sentOnce a (tr.take j) i s) ∨
       (tsOkNow a (p ++ [.received x]) = true ∧
        ∃ ticks, x.d.rttSampleTicks = some ticks ∧ ticks.toNat < 2147483648 ∧ r = ticks.toNat))

/- RFC 6298 §3, verbatim:

  effects in the estimated RTT.  A TCP implementation MUST take at
  least one RTT measurement per RTT (unless that is not possible per
  Karn's algorithm).
-/

/-- With Timestamps, the arrival at `j` echoes in a TSecr the TSval of a
non-<RST> segment this end sent less than 2^31 ms before it (RFC 7323 §4.1:
"These TSval values are echoed in TSecr values in the reverse direction."; §5.2
orders timestamp values within 2^31). Only then does its TSecr give a valid
measurement. TSecr echoes TS.Recent (§3.2), and a received <RST>'s Timestamps
option "MUST NOT be used to update connection state information" (§5.2), so the
TSval of a reset this end sent is never echoed. RFC 7323 defines one Timestamps
option per segment; of a segment carrying more, the first is read, on both
sides. -/
def TsEchoRecent (tr : List (Entry Message)) (j : Nat) : Prop :=
  ∃ x m, tr[j]? = some (.received x m) ∧ ∃ q, x.seg.tsValues.head? = some q ∧
    ∃ k s n, k < j ∧ tr[k]? = some (.sent s n) ∧ s.seg.header.flags.rst = false ∧
      s.t ≤ x.t ∧ x.t - s.t < 2147483648 ∧
      ∃ v, s.seg.tsValues.head? = some v ∧ v.1 = q.2

/-- Karn permits an RTT sample when the ACK covers only singly sent data, no
intervening loss obscures timing, and the ACK acknowledges every octet of
the segment sent at `i` (RFC 6298 §3: the segment is measured from its
transmission to its acknowledgment, and a partial ACK does not acknowledge
it); with Timestamps a sample is possible when the ACK echoes a TSval
this end sent less than 2^31 ms before (`TsEchoRecent`). Timestamps are read
over the log through the ACK at `j` (`tr.take (j + 1)`), as `RttmOk` reads
them: a <SYN,ACK> carrying TSopt agrees them (RFC 7323 §3.2). -/
def RttSamplingPossible (a : Agreed) (tr : List (Entry Message)) (i j : Nat) : Prop :=
  (tsOkNow a (proj (tr.take (j + 1))) = false →
      (∀ i' s' n', i' < j → tr[i']? = some (.sent s' n') →
        streamSend a (proj (tr.take i')) s'.seg = true →
        (∃ y', occupies s'.seg y' = true ∧ outstanding (sndState a (proj (tr.take j))) y' = true ∧
          lt32 y' (sndState a (proj (tr.take (j + 1)))).una = true) →
        sentOnce a (tr.take j) i' s') ∧
      (∀ k e, i < k → k < j → tr[k]? = some e →
        match e with
        | .lossDetected _ _ | .timerExpired _ => False
        | .sent z _ => ∀ y', retransmits a (proj (tr.take k)) z.seg y' = false
        | _ => True) ∧
      (∀ s n, (tr.take j)[i]? = some (.sent s n) → ∀ y, occupies s.seg y = true →
        lt32 y (sndState a (proj (tr.take (j + 1)))).una = true)) ∧
  (tsOkNow a (proj (tr.take (j + 1))) = true → TsEchoRecent tr j)

private theorem withPrefixAux_append_rtt (acc l m : List Event) :
    withPrefixAux acc (l ++ m) = withPrefixAux acc l ++ withPrefixAux (acc ++ l) m := by
  induction l generalizing acc with
  | nil => simp [withPrefixAux]
  | cons x l ih => simp [withPrefixAux, ih, List.append_assoc]

/-- The peer's handshake SYN segments of a log stay its handshake SYN
segments as the log grows. -/
theorem mem_peerSyns_append {p : List Event} {s : Segment} (q : List Event)
    (h : s ∈ peerSyns p) : s ∈ peerSyns (p ++ q) := by
  unfold peerSyns at h ⊢
  have hrx : rxs (p ++ q) = rxs p ++ rxs q := by simp [rxs, List.filterMap_append]
  have hwp : withPrefix (p ++ q) = withPrefix p ++ withPrefixAux p q := by
    simp [withPrefix, withPrefixAux_append_rtt]
  rw [hrx, hwp, List.find?_append, List.findSome?_append]
  simp only [List.filterMap_cons, List.filterMap_nil, id] at h ⊢
  revert h
  cases (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) <;>
    cases (withPrefix p).findSome? (fun pe => match pe.2 with
      | .received r =>
        if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg
        else none
      | _ => none) <;>
    first
    | (simp_all; done)
    | (simp_all; split <;> simp_all)

/-- Timestamps once in force stay in force as the log grows (RFC 7323 §3.2:
the negotiation reads the first handshake SYN segments of each side). -/
theorem tsOkNow_append_of_true {a : Agreed} {p : List Event} (q : List Event)
    (h : tsOkNow a p = true) : tsOkNow a (p ++ q) = true := by
  unfold tsOkNow handshakeSeen at h ⊢
  simp only [Bool.and_eq_true, List.any_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨hps, hos⟩, hts⟩, ⟨s, hs, hs'⟩⟩, ⟨o, ho, ho'⟩⟩ := h
  have hours : ourSyns (p ++ q) = ourSyns p ++ ourSyns q := by
    simp [ourSyns, txs, List.filterMap_append, List.filter_append]
  obtain ⟨ps, hps'⟩ := Option.isSome_iff_exists.mp hps
  have hpsq : peerSyn (p ++ q) = some ps := by
    unfold peerSyn at hps' ⊢
    rw [show rxs (p ++ q) = rxs p ++ rxs q by simp [rxs, List.filterMap_append],
      List.find?_append, hps']
    rfl
  refine ⟨⟨⟨⟨by rw [hpsq]; rfl, ?_⟩, hts⟩, ⟨s, mem_peerSyns_append q hs, hs'⟩⟩,
    ⟨o, by rw [hours]; exact List.mem_append_left _ ho, ho'⟩⟩
  rw [hours]
  cases hp : ourSyns p with
  | nil => rw [hp] at ho; cases ho
  | cons _ _ => simp

theorem tsEchoRecent_append (tr tail : List (Entry Message)) (j : Nat) (hj : j < tr.length) :
    TsEchoRecent (tr ++ tail) j ↔ TsEchoRecent tr j := by
  unfold TsEchoRecent
  rw [List.getElem?_append_left hj]
  constructor
  · rintro ⟨x, m, hx, q, hq, k, s, n, hk, hs, rest⟩
    exact ⟨x, m, hx, q, hq, k, s, n, hk, by rwa [List.getElem?_append_left (by omega)] at hs, rest⟩
  · rintro ⟨x, m, hx, q, hq, k, s, n, hk, hs, rest⟩
    exact ⟨x, m, hx, q, hq, k, s, n, hk, by rwa [List.getElem?_append_left (by omega)], rest⟩

theorem rttSamplingPossible_append (a : Agreed) (tr tail : List (Entry Message))
    (i j : Nat) (hj : j < tr.length) :
    RttSamplingPossible a (tr ++ tail) i j ↔ RttSamplingPossible a tr i j := by
  have htake : ∀ {k}, k ≤ j + 1 → (tr ++ tail).take k = tr.take k :=
    fun hk => List.take_append_of_le_length (by omega)
  have hget : ∀ {k}, k < j → (tr ++ tail)[k]? = tr[k]? :=
    fun hk => List.getElem?_append_left (by omega)
  unfold RttSamplingPossible
  rw [htake (Nat.le_succ _), htake (Nat.le_refl _), tsEchoRecent_append tr tail j hj]
  refine and_congr_left fun _ => ?_
  constructor <;> intro h hts <;> obtain ⟨cover, gap, whole⟩ := h hts
  · refine ⟨?_, ?_, whole⟩
    · intro k tx n hk htx hstream hack
      exact cover k tx n hk (by rwa [hget hk]) (by rwa [htake (by omega)]) hack
    · intro k e hik hkj he
      have step := gap k e hik hkj (by rwa [hget hkj])
      cases e <;> try exact step
      simpa only [htake (show k ≤ j + 1 by omega)] using step
  · refine ⟨?_, ?_, whole⟩
    · intro k tx n hk htx hstream hack
      exact cover k tx n hk (by rwa [hget hk] at htx) (by rwa [htake (by omega)] at hstream) hack
    · intro k e hik hkj he
      have step := gap k e hik hkj (by rwa [hget hkj] at he)
      cases e <;> try exact step
      simpa only [htake (show k ≤ j + 1 by omega)] using step

/-- RFC 6298 §3: "A TCP implementation MUST take at least one RTT
measurement per RTT (unless that is not possible per Karn's algorithm)."
Between the transmission of a segment sent once and the end of the immediate
reaction burst of the ACK that acknowledges it, a measurement is made —
exempt without Timestamps when Karn's algorithm prevents unambiguous sampling
(either the ACK also newly acknowledges a retransmitted position, or a
retransmission / loss detection / RTO occurred between transmission `i` and
acknowledgment `j`). With Timestamps (`tsOkNow = true`), the measurement is
owed when the ACK echoes a TSval this end sent less than 2^31 ms before
(`TsEchoRecent`); an echo of no such TSval gives no valid measurement. -/
def RttPerRttOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i j s n x m, i < j → reactionEnd tr j < tr.length →
    tr[i]? = some (.sent s n) → tr[j]? = some (.received x m) →
    streamSend a (proj (tr.take i)) s.seg = true → sentOnce a (tr.take j) i s →
    (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj (tr.take j))) y = true ∧
      lt32 y (sndState a (proj (tr.take (j + 1)))).una = true) →
    RttSamplingPossible a tr i j →
    ∃ k, i < k ∧ k < reactionEnd tr j ∧ ∃ t r, tr[k]? = some (.rtt t r)

/-- `RttPerRttOk` for a connection that may have opened from a SYN cookie
(RFC 4987 §3.6): the same rule, except that the <SYN,ACK> of a cookie
connection (`cookie = true`) owes no measurement. Its send time is not
kept: the record rebuilt it from the <ACK> that acknowledges it. -/
def RttPerRttOkWith (cookie : Bool) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i j s n x m, i < j → reactionEnd tr j < tr.length →
    tr[i]? = some (.sent s n) → tr[j]? = some (.received x m) →
    (cookie = false ∨ s.seg.header.flags.syn = false) →
    streamSend a (proj (tr.take i)) s.seg = true → sentOnce a (tr.take j) i s →
    (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj (tr.take j))) y = true ∧
      lt32 y (sndState a (proj (tr.take (j + 1)))).una = true) →
    RttSamplingPossible a tr i j →
    ∃ k, i < k ∧ k < reactionEnd tr j ∧ ∃ t r, tr[k]? = some (.rtt t r)

/-- `RttPerRttOk` gives the rule with any cookie flag. -/
theorem RttPerRttOk.withCookie {a : Agreed} {tr : List (Entry Message)}
    (h : RttPerRttOk a tr) (cookie : Bool) : RttPerRttOkWith cookie a tr :=
  fun i j s n x m hij hend hs hx _ => h i j s n x m hij hend hs hx

/-- Without a cookie the rule is `RttPerRttOk`. -/
theorem rttPerRttOkWith_false_iff (a : Agreed) (tr : List (Entry Message)) :
    RttPerRttOkWith false a tr ↔ RttPerRttOk a tr :=
  ⟨fun h i j s n x m hij hend hs hx => h i j s n x m hij hend hs hx (Or.inl rfl),
    fun h => h.withCookie false⟩

/-! ## RFC 9293 §3.8.3: R1 and R2 -/

/- RFC 9293 §3.8.3, verbatim:

  (a)  There are two thresholds R1 and R2 measuring the amount of
       retransmission that has occurred for the same segment.  R1 and
       R2 might be measured in time units or as a count of
       retransmissions (with the current RTO and corresponding backoffs
       as a conversion factor, if needed).
-/

/-- Transmissions of position `y` since it last became outstanding, and the
time of the first of them. -/
def transmissions (a : Agreed) (tr : List (Entry Message)) (y : UInt32) : Nat × Option Nat :=
  (prefixes tr).foldl (fun acc pe =>
    let q := proj pe.1
    match pe.2 with
    | .sent x _ =>
      if streamSend a q x.seg && occupies x.seg y then (acc.1 + 1, acc.2.or (some x.t)) else acc
    | _ => if outstanding (sndState a (proj (pe.1 ++ [pe.2]))) y then acc else (0, none)) (0, none)

/-- Time when the sender's unacknowledged window last stalled with position `y`
outstanding (RFC 9293 §3.8.3, §3.8.6.1 MUST-37, §3.9.1.1 / §3.10.8): set on
the first stream transmission when `y` becomes outstanding, reset to the ACK's
arrival time whenever a processed ACK advances `SND.UNA` or answers a
zero-window probe while `y` remains outstanding, and cleared when `y` stops
being outstanding. -/
def stalledSince (a : Agreed) (tr : List (Entry Message)) (y : UInt32) : Option Nat :=
  (prefixes tr).foldl (fun acc pe =>
    let q := proj pe.1
    let qAfter := proj (pe.1 ++ [pe.2])
    let stBefore := sndState a q
    let stAfter := sndState a qAfter
    match pe.2 with
    | .sent x _ =>
      if streamSend a q x.seg && occupies x.seg y then acc.or (some x.t) else acc
    | .received r _ =>
      let zeroNow :=
        zeroWindowRegime a q ||
        zeroWindowRegime a qAfter
      if !outstanding stAfter y then none
      else if stBefore.una != stAfter.una || (r.seg.header.flags.ack && r.d.action == .process && zeroNow) then
        some r.t
      else acc
    | _ => if outstanding stAfter y then acc else none) none

theorem stalledSince_append_singleton {M : Type} (a : Agreed) (tr : List (Entry M)) (e : Entry M) (y : UInt32) :
    stalledSince a (tr ++ [e]) y =
      match e with
      | .sent x _ =>
        if streamSend a (proj tr) x.seg && occupies x.seg y
        then (stalledSince a tr y).or (some x.t) else stalledSince a tr y
      | .received r _ =>
        let zeroNow :=
          zeroWindowRegime a (proj tr) ||
          zeroWindowRegime a (proj (tr ++ [e]))
        if !outstanding (sndState a (proj (tr ++ [e]))) y then none
        else if (sndState a (proj tr)).una != (sndState a (proj (tr ++ [e]))).una ||
            (r.seg.header.flags.ack && r.d.action == .process && zeroNow) then some r.t
        else stalledSince a tr y
      | _ => if outstanding (sndState a (proj (tr ++ [e]))) y then stalledSince a tr y else none := by
  unfold stalledSince
  rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem acksNew_false_of_duplicate {a : Agreed} {p : List Event} {x : Rx}
    (duplicate : isDuplicateAck a p x = true) : acksNew a p x = false := by
  simp only [isDuplicateAck, Bool.and_eq_true, beq_iff_eq] at duplicate
  have ack := duplicate.1.2
  let u := (sndState a p).una
  have same : lt32 u u = false := by
    unfold lt32 SerialArithmetic.classify
    by_cases valid : SerialArithmetic.Valid SerialArithmetic.tcpBits u.toNat <;> simp [valid]
  have aux : ∀ (l r : List Event), withPrefixAux r l = prefixesAux r l := by
    intro l
    induction l with
    | nil => intro r; rfl
    | cons e tail ih => intro r; simp [withPrefixAux, prefixesAux, ih]
  have hp : withPrefix (p ++ [.received x]) = withPrefix p ++ [(p, .received x)] := by
    simpa only [withPrefix, aux, prefixes] using prefixes_append_singleton p (.received x)
  have step : sndState a (p ++ [.received x]) = sndStep a (sndState a p) (p, .received x) := by
    unfold sndState
    rw [hp, List.foldl_append]
    rfl
  unfold acksNew
  rw [step]
  change lt32 u (sndStep a (sndState a p) (p, .received x)).una = false
  simp only [sndStep]
  split
  · simp [ack, ← show u = (sndState a p).una from rfl, same]
  · split <;> exact same

theorem dupAcks_snoc_received (a : Agreed) (tr : List (Entry Message)) (x : Rx) (m : RecvMore) :
    dupAcks a (tr ++ [.received x m]) =
      if acksNew a (proj tr) x then 0
      else if isDuplicateAck a (proj tr) x then dupAcks a tr + 1 else dupAcks a tr := by
  unfold dupAcks
  rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem dupAcks_take_lastTrigger (a : Agreed) {tr : List (Entry Message)}
    {j : Nat} {e : Entry Message} (trigger : lastTrigger tr = some (j, e)) :
    dupAcks a tr = dupAcks a (tr.take (j + 1)) := by
  induction tr using List.reverseRecOn with
  | nil => simp [lastTrigger] at trigger
  | append_singleton pre last ih =>
    cases react : last.isReaction with
    | true =>
      have ht : lastTrigger pre = some (j, e) := by
        rwa [lastTrigger_snoc_reaction _ _ react] at trigger
      have hlt := (List.getElem?_eq_some_iff.mp (lastTrigger_getElem? ht)).1
      rw [List.take_append_of_le_length (by omega), ← ih ht]
      unfold dupAcks
      rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases last <;> simp_all [Entry.isReaction]
    | false =>
      have ht : lastTrigger (pre ++ [last]) = some (pre.length, last) := by
        simpa using lastTrigger_of_getLast (List.getLast?_concat (l := pre) (a := last)) react
      rw [ht] at trigger
      have heq := (Prod.mk.inj (Option.some.inj trigger)).1
      subst j
      rw [List.take_of_length_le (by simp)]

private theorem dupAcks_three_of_entry (a : Agreed) {tr : List (Entry Message)}
    {j : Nat} {x : Rx} {m : RecvMore} (trigger : lastTrigger tr = some (j, .received x m))
    (eligible : entersFastRecovery a (tr.take j) x = true) : dupAcks a tr = 3 := by
  have hget := lastTrigger_getElem? trigger
  simp only [entersFastRecovery, Bool.and_eq_true, decide_eq_true_eq] at eligible
  have dupe := eligible.1.1.1
  rw [dupAcks_take_lastTrigger a trigger, List.take_add_one, hget]
  change dupAcks a ((tr.take j) ++ [.received x m]) = 3
  rw [dupAcks_snoc_received]
  simp [acksNew_false_of_duplicate dupe, dupe, eligible.1.1.2]

/-- The congestion record that starts recovery answers the third duplicate ACK. -/
theorem dupAcks_three_of_fastRetransmitRecord (a : Agreed) {tr : List (Entry Message)}
    (cause : fastRetransmitRecord a tr = true) : dupAcks a tr = 3 := by
  unfold fastRetransmitRecord at cause
  split at cause
  · exact dupAcks_three_of_entry a ‹_› cause
  · rename_i j t y trigger
    have hget := lastTrigger_getElem? trigger
    rw [dupAcks_take_lastTrigger a trigger, List.take_add_one, hget]
    change dupAcks a ((tr.take j) ++ [.lossDetected t y]) = 3
    have hkeep : dupAcks a ((tr.take j) ++ [.lossDetected t y]) = dupAcks a (tr.take j) := by
      unfold dupAcks
      rw [prefixes_append_singleton, List.foldl_append]
      rfl
    rw [hkeep]
    unfold fastRetransmitLoss at cause
    split at cause
    · exact dupAcks_three_of_entry a ‹_› (by simpa only [Bool.and_eq_true] using (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp cause).1).1)
    · cases cause
  · cases cause

private theorem transmissions_time_mem (a : Agreed) (tr : List (Entry Message)) (y : UInt32)
    (t : Nat) (h : (transmissions a tr y).2 = some t) :
    ∃ i < tr.length, (tr[i]?).map Entry.time = some t := by
  induction tr using List.reverseRecOn with
  | nil => simp [transmissions, prefixes, prefixesAux] at h
  | append_singleton init e ih =>
    unfold transmissions at h
    rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    change (match e with
      | .sent x _ =>
        if streamSend a (proj init) x.seg && occupies x.seg y
        then ((transmissions a init y).1 + 1, (transmissions a init y).2.or (some x.t))
        else transmissions a init y
      | _ => if outstanding (sndState a (proj (init ++ [e]))) y then transmissions a init y else (0, none)).2 = some t at h
    cases e with
    | sent x m =>
      dsimp only at h
      split at h
      · cases hcur : (transmissions a init y).2 with
        | none =>
          rw [hcur] at h
          simp only [Option.or_some] at h
          cases h
          refine ⟨init.length, by simp, ?_⟩
          simp [Entry.time]
        | some t0 =>
          rw [hcur] at h
          simp only [Option.some_or] at h
          cases h
          obtain ⟨i, hi, him⟩ := ih hcur
          refine ⟨i, by simp; omega, ?_⟩
          rw [List.getElem?_append_left hi]
          exact him
      · obtain ⟨i, hi, him⟩ := ih h
        refine ⟨i, by simp; omega, ?_⟩
        rw [List.getElem?_append_left hi]
        exact him
    | _ =>
      dsimp only at h
      split at h
      · obtain ⟨i, hi, him⟩ := ih h
        refine ⟨i, by simp; omega, ?_⟩
        rw [List.getElem?_append_left hi]
        exact him
      · cases h

/-- Whenever `SND.UNA` does not advance and no zero-window probe ACK arrives
while `y` remains outstanding, `stalledSince` coincides with
`(transmissions a tr y).2`. -/
theorem stalledSince_eq_transmissions_of_no_una_advance (a : Agreed)
    (tr : List (Entry Message)) (y : UInt32)
    (hno : ∀ i r m, tr[i]? = some (.received r m) →
      outstanding (sndState a (proj (tr.take (i + 1)))) y = true →
      (sndState a (proj (tr.take i))).una = (sndState a (proj (tr.take (i + 1)))).una ∧
      (r.seg.header.flags.ack = true → r.d.action = .process →
        zeroWindowRegime a (proj (tr.take i)) = false ∧
        zeroWindowRegime a (proj (tr.take (i + 1))) = false)) :
    stalledSince a tr y = (transmissions a tr y).2 := by
  induction tr using List.reverseRecOn with
  | nil => rfl
  | append_singleton init e ih =>
    have hno_init : ∀ i r m, init[i]? = some (.received r m) →
        outstanding (sndState a (proj (init.take (i + 1)))) y = true →
        (sndState a (proj (init.take i))).una = (sndState a (proj (init.take (i + 1)))).una ∧
        (r.seg.header.flags.ack = true → r.d.action = .process →
          zeroWindowRegime a (proj (init.take i)) = false ∧
          zeroWindowRegime a (proj (init.take (i + 1))) = false) := by
      intro i r m hi hout
      have hlt : i < init.length := (List.getElem?_eq_some_iff.1 hi).1
      have hti : (init ++ [e]).take i = init.take i := by
        rw [List.take_append_of_le_length (by omega)]
      have hti1 : (init ++ [e]).take (i + 1) = init.take (i + 1) := by
        rw [List.take_append_of_le_length (by omega)]
      have hget : (init ++ [e])[i]? = some (.received r m) := by
        rw [List.getElem?_append_left hlt]; exact hi
      have h := hno i r m hget (by rw [hti1]; exact hout)
      rwa [hti, hti1] at h
    have hprev := ih hno_init
    have hstep_s : stalledSince a (init ++ [e]) y =
        match e with
        | .sent x _ =>
          if streamSend a (proj init) x.seg && occupies x.seg y
          then (stalledSince a init y).or (some x.t) else stalledSince a init y
        | .received r _ =>
          let zeroNow :=
            zeroWindowRegime a (proj init) ||
            zeroWindowRegime a (proj (init ++ [e]))
          if !outstanding (sndState a (proj (init ++ [e]))) y then none
          else if (sndState a (proj init)).una != (sndState a (proj (init ++ [e]))).una ||
              (r.seg.header.flags.ack && r.d.action == .process && zeroNow) then some r.t
          else stalledSince a init y
        | _ => if outstanding (sndState a (proj (init ++ [e]))) y then stalledSince a init y else none := by
      unfold stalledSince
      rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases e <;> rfl
    have hstep_t : (transmissions a (init ++ [e]) y).2 =
        (match e with
        | .sent x _ =>
          if streamSend a (proj init) x.seg && occupies x.seg y
          then ((transmissions a init y).1 + 1, (transmissions a init y).2.or (some x.t))
          else transmissions a init y
        | _ => if outstanding (sndState a (proj (init ++ [e]))) y then transmissions a init y else (0, none)).2 := by
      unfold transmissions
      rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hstep_s, hstep_t]
    cases e with
    | sent x m =>
      dsimp only
      split <;> simp [hprev]
    | received r m =>
      dsimp only
      cases hout : outstanding (sndState a (proj (init ++ [.received r m]))) y
      · simp
      · have hget : (init ++ [Entry.received r m])[init.length]? = some (Entry.received r m) := by simp
        have ht1 : (init ++ [Entry.received r m]).take init.length = init := by
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        have ht2 : (init ++ [Entry.received r m]).take (init.length + 1) = init ++ [Entry.received r m] := by
          have : (init ++ [Entry.received r m]).length = init.length + 1 := by simp
          rw [← this, List.take_length]
        obtain ⟨heq, hz⟩ := hno init.length r m hget (by rw [ht2]; exact hout)
        rw [ht1, ht2] at heq hz
        have hcond : (r.seg.header.flags.ack && (r.d.action == .process) &&
            (zeroWindowRegime a (proj init) ||
             zeroWindowRegime a (proj (init ++ [.received r m])))) = false := by
          cases hack : r.seg.header.flags.ack <;> cases hact : r.d.action <;> try rfl
          obtain ⟨hz1, hz2⟩ := hz hack hact
          simp [hz1, hz2]
        simp [heq, hcond, hprev]
    | _ =>
      dsimp only
      split <;> simp [hprev]

/-- Under monotonic entry times (`EntryTimesOk tr`), whenever every received
segment that leaves `y` outstanding follows a transmission of `y`,
`stalledSince` is never earlier than the first transmission time
`(transmissions a tr y).2`. -/
theorem transmissions_le_stalledSince (a : Agreed) (tr : List (Entry Message)) (y : UInt32)
    (htimes : EntryTimesOk tr)
    (hsent : ∀ i r m, tr[i]? = some (.received r m) →
      outstanding (sndState a (proj (tr.take (i + 1)))) y = true →
      (transmissions a (tr.take i) y).2.isSome = true) :
    ((stalledSince a tr y).isSome = true → (transmissions a tr y).2.isSome = true) ∧
    ∀ t1 t2, (transmissions a tr y).2 = some t1 → stalledSince a tr y = some t2 → t1 ≤ t2 := by
  induction tr using List.reverseRecOn with
  | nil => simp [transmissions, stalledSince, prefixes, prefixesAux]
  | append_singleton init e ih =>
    have htimes_init : EntryTimesOk init := by
      intro i j hij x1 x2 hx1 hx2
      have hi : i < init.length := (List.getElem?_eq_some_iff.1 hx1).1
      have hj : j < init.length := (List.getElem?_eq_some_iff.1 hx2).1
      exact htimes i j hij x1 x2 (by rw [List.getElem?_append_left hi]; exact hx1)
        (by rw [List.getElem?_append_left hj]; exact hx2)
    have hsent_init : ∀ i r m, init[i]? = some (.received r m) →
        outstanding (sndState a (proj (init.take (i + 1)))) y = true →
        (transmissions a (init.take i) y).2.isSome = true := by
      intro i r m hi hout
      have hlt : i < init.length := (List.getElem?_eq_some_iff.1 hi).1
      have hti : (init ++ [e]).take i = init.take i := by
        rw [List.take_append_of_le_length (by omega)]
      have hti1 : (init ++ [e]).take (i + 1) = init.take (i + 1) := by
        rw [List.take_append_of_le_length (by omega)]
      have hget : (init ++ [e])[i]? = some (.received r m) := by
        rw [List.getElem?_append_left hlt]; exact hi
      have h := hsent i r m hget (by rw [hti1]; exact hout)
      rwa [hti] at h
    obtain ⟨hdom, hle⟩ := ih htimes_init hsent_init
    have hstep_s : stalledSince a (init ++ [e]) y =
        match e with
        | .sent x _ =>
          if streamSend a (proj init) x.seg && occupies x.seg y
          then (stalledSince a init y).or (some x.t) else stalledSince a init y
        | .received r _ =>
          let zeroNow :=
            zeroWindowRegime a (proj init) ||
            zeroWindowRegime a (proj (init ++ [e]))
          if !outstanding (sndState a (proj (init ++ [e]))) y then none
          else if (sndState a (proj init)).una != (sndState a (proj (init ++ [e]))).una ||
              (r.seg.header.flags.ack && r.d.action == .process && zeroNow) then some r.t
          else stalledSince a init y
        | _ => if outstanding (sndState a (proj (init ++ [e]))) y then stalledSince a init y else none := by
      unfold stalledSince
      rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases e <;> rfl
    have hstep_t : (transmissions a (init ++ [e]) y).2 =
        (match e with
        | .sent x _ =>
          if streamSend a (proj init) x.seg && occupies x.seg y
          then ((transmissions a init y).1 + 1, (transmissions a init y).2.or (some x.t))
          else transmissions a init y
        | _ => if outstanding (sndState a (proj (init ++ [e]))) y then transmissions a init y else (0, none)).2 := by
      unfold transmissions
      rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hstep_s, hstep_t]
    cases e with
    | sent x m =>
      dsimp only
      split
      · constructor
        · intro _; cases (transmissions a init y).2 <;> simp
        · intro t1 t2 ht1 ht2
          cases hct : (transmissions a init y).2 with
          | none =>
            have hcs : stalledSince a init y = none := by
              cases hcs' : stalledSince a init y with
              | none => rfl
              | some _ =>
                have := hdom (by simp [hcs'])
                simp [hct] at this
            rw [hct] at ht1; rw [hcs] at ht2
            simp only [Option.or_some] at ht1 ht2
            cases ht1; cases ht2; exact Nat.le_refl _
          | some t0 =>
            rw [hct] at ht1; simp only [Option.some_or] at ht1; cases ht1
            cases hcs : stalledSince a init y with
            | none =>
              rw [hcs] at ht2; simp only [Option.or_some] at ht2; cases ht2
              obtain ⟨i, hi, him⟩ := transmissions_time_mem a init y t1 hct
              obtain ⟨ei, hei, hte⟩ : ∃ ei, init[i]? = some ei ∧ ei.time = t1 := by
                cases hgi : init[i]? with
                | none => rw [hgi] at him; cases him
                | some ei => rw [hgi] at him; simp at him; exact ⟨ei, rfl, him⟩
              have hle_e := htimes i init.length hi ei (Entry.sent x m)
                (by rw [List.getElem?_append_left hi]; exact hei) (by simp)
              rw [← hte]
              exact hle_e
            | some ts =>
              rw [hcs] at ht2; simp only [Option.some_or] at ht2; cases ht2
              exact hle t1 t2 hct hcs
      · exact ⟨hdom, hle⟩
    | received r m =>
      dsimp only
      cases hout : outstanding (sndState a (proj (init ++ [.received r m]))) y
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hcond : ((sndState a (proj init)).una != (sndState a (proj (init ++ [.received r m]))).una ||
            r.seg.header.flags.ack && (r.d.action == .process) &&
              (zeroWindowRegime a (proj init) ||
               zeroWindowRegime a (proj (init ++ [.received r m])))) = true
        · simp only [hcond, ↓reduceIte]
          constructor
          · intro _
            have hget : (init ++ [Entry.received r m])[init.length]? = some (Entry.received r m) := by simp
            have ht1 : (init ++ [Entry.received r m]).take init.length = init := by
              rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
            have ht2 : (init ++ [Entry.received r m]).take (init.length + 1) = init ++ [Entry.received r m] := by
              have : (init ++ [Entry.received r m]).length = init.length + 1 := by simp
              rw [← this, List.take_length]
            have h := hsent init.length r m hget (by rw [ht2]; exact hout)
            rwa [ht1] at h
          · intro t1 t2 ht1 ht2
            cases ht2
            obtain ⟨i, hi, him⟩ := transmissions_time_mem a init y t1 ht1
            obtain ⟨ei, hei, hte⟩ : ∃ ei, init[i]? = some ei ∧ ei.time = t1 := by
              cases hgi : init[i]? with
              | none => rw [hgi] at him; cases him
              | some ei => rw [hgi] at him; simp at him; exact ⟨ei, rfl, him⟩
            have hle_e := htimes i init.length hi ei (Entry.received r m)
              (by rw [List.getElem?_append_left hi]; exact hei) (by simp)
            rw [← hte]
            exact hle_e
        · simp only [hcond]
          exact ⟨hdom, hle⟩
    | _ =>
      dsimp only
      split
      · exact ⟨hdom, hle⟩
      · simp

/- RFC 9293 §3.8.6.1, verbatim:

  As long as the receiving TCP peer continues to send acknowledgments in
  response to the probe segments, the sending TCP peer MUST allow the
  connection to stay open (MUST-37).
-/

/-- Unanswered transmissions of position `y` during zero-window probing:
resets whenever `y` stops being outstanding or whenever a processed ACK
arrives while the peer's advertised window is zero (RFC 9293 §3.8.6.1,
MUST-37), so answered probes never accumulate toward R1/R2. -/
def probeTransmissions (a : Agreed) (tr : List (Entry Message)) (y : UInt32) : Nat × Option Nat :=
  (prefixes tr).foldl (fun acc pe =>
    let q := proj pe.1
    let qAfter := proj (pe.1 ++ [pe.2])
    match pe.2 with
    | .sent x _ =>
      if zeroWindowRegime a q && !x.seg.header.flags.syn &&
          streamSend a q x.seg && occupies x.seg y then (acc.1 + 1, acc.2.or (some x.t)) else acc
    | .received r _ =>
      let zeroNow :=
        zeroWindowRegime a q ||
        zeroWindowRegime a qAfter
      if !outstanding (sndState a qAfter) y || (r.seg.header.flags.ack && r.d.action == .process && zeroNow) then
        (0, none)
      else acc
    | _ => if outstanding (sndState a qAfter) y then acc else (0, none)) (0, none)

/-- A SYN or SYN,ACK cannot add to zero-window probe accounting. -/
theorem probeTransmissions_snoc_syn (a : Agreed) (tr : List (Entry Message))
    (x : Tx) (m : SendMore) (hsyn : x.seg.header.flags.syn = true) (y : UInt32) :
    probeTransmissions a (tr ++ [.sent x m]) y = probeTransmissions a tr y := by
  unfold probeTransmissions
  rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  simp [hsyn]

/-- A transmission outside the zero-window regime cannot start a probe count. -/
theorem probeTransmissions_snoc_outside_regime (a : Agreed) (tr : List (Entry Message))
    (x : Tx) (m : SendMore) (hregime : zeroWindowRegime a (proj tr) = false) (y : UInt32) :
    probeTransmissions a (tr ++ [.sent x m]) y = probeTransmissions a tr y := by
  unfold probeTransmissions
  rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  simp [hregime]

/-- Effective transmissions of position `y` for R1/R2 thresholds: counts only
unanswered probes since the last processed ACK when the effective send window
is zero (`adoptedZero`, MUST-37), and all transmissions since `y` became
outstanding otherwise. -/
def effectiveTransmissions (a : Agreed) (tr : List (Entry Message)) (y : UInt32) : Nat × Option Nat :=
  if zeroWindowRegime a (proj tr) then probeTransmissions a tr y else transmissions a tr y

/-- The peer answers zero-window probes (§3.8.6.1, MUST-37): its effective window is
zero, a probe was sent, and an ACK arrived after the last probe. -/
def probesAnswered (a : Agreed) (p : List Event) : Bool :=
  adoptedZero a p &&
  match ((withPrefix p).filter fun pe => match pe.2 with
      | .sent x => isEffProbe a pe.1 x.seg
      | _ => false).getLast? with
  | none => false
  | some last =>
    ((withPrefix p).drop (last.1.length + 1)).any fun pe => match pe.2 with
      | .received r => r.seg.header.flags.ack && r.d.action == .process
      | _ => false

/-- The local first-send deferral is invisible to the protocol history. -/
theorem proj_snoc_lowerDeferred (tr : List (Entry Message)) (t : Nat) (y : UInt32) (syn : Bool) :
    proj (tr ++ [.lowerDeferred t y syn]) = proj tr := by
  unfold proj
  rw [List.filterMap_append]
  exact List.append_nil _

/-- A due timer leaves the origin of the stall unchanged. -/
theorem deferredRtoOrigin_snoc_timer (a : Agreed) (tr : List (Entry Message)) (t : Nat) :
    deferredRtoOrigin a (tr ++ [.timerExpired t]) = deferredRtoOrigin a tr := by
  unfold deferredRtoOrigin
  rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- A first-send deferral records the position, origin and probe clock. -/
theorem deferredRtoOrigin_snoc_lowerDeferred (a : Agreed) (tr : List (Entry Message))
    (t : Nat) (y : UInt32) (syn : Bool)
    (hflight : earliestOutstanding a (proj tr) = none) (horigin : deferredRtoOrigin a tr = none) :
    deferredRtoOrigin a (tr ++ [.lowerDeferred t y syn]) =
      some ⟨t, y, syn, if zeroWindowRegime a (proj tr) then some t else none⟩ := by
  unfold deferredRtoOrigin at *
  rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [horigin, hflight]
  rfl

/-- Initially deferring an occupying segment starts the stall even though
the TCP sending state still has no octet outstanding. -/
theorem earliestRtoPosition_snoc_lowerDeferred (a : Agreed) (tr : List (Entry Message))
    (t : Nat) (y : UInt32) (syn : Bool)
    (hflight : earliestOutstanding a (proj tr) = none) (horigin : deferredRtoOrigin a tr = none) :
    earliestRtoPosition a (tr ++ [.lowerDeferred t y syn]) = some y := by
  simp [earliestRtoPosition, proj_snoc_lowerDeferred, hflight,
    deferredRtoOrigin_snoc_lowerDeferred a tr t y syn hflight horigin]

/-- The ordinary retransmission clock includes time spent waiting for the
first send. User-timeout accounting still uses the transmitted stream. -/
def ordinaryRtoStallSince (a : Agreed) (tr : List (Entry Message)) (y : UInt32) : Option Nat :=
  let deferred := (deferredRtoOrigin a tr).filter (fun origin => origin.seq == y)
  (deferred.map (·.time)).or (stalledSince a tr y)

/-- An unanswered probe can have its first retransmission clock armed while
the lower layer is still holding it. -/
def rtoProbeSince (a : Agreed) (tr : List (Entry Message)) (y : UInt32) : Option Nat :=
  let deferred := (deferredRtoOrigin a tr).filter (fun origin => origin.seq == y)
  (deferred.bind (·.probe)).or (probeTransmissions a tr y).2

/-- The first local deferral starts the retransmission clock at its own
observation time. -/
theorem ordinaryRtoStallSince_snoc_lowerDeferred (a : Agreed) (tr : List (Entry Message))
    (t : Nat) (y : UInt32) (syn : Bool)
    (hflight : earliestOutstanding a (proj tr) = none) (horigin : deferredRtoOrigin a tr = none) :
    ordinaryRtoStallSince a (tr ++ [.lowerDeferred t y syn]) y = some t := by
  simp [ordinaryRtoStallSince, deferredRtoOrigin_snoc_lowerDeferred a tr t y syn hflight horigin]

/-- In the zero-window regime the first local deferral also starts the
probe clock. -/
theorem rtoProbeSince_snoc_lowerDeferred (a : Agreed) (tr : List (Entry Message))
    (t : Nat) (y : UInt32) (syn : Bool)
    (hflight : earliestOutstanding a (proj tr) = none) (horigin : deferredRtoOrigin a tr = none)
    (hprobe : zeroWindowRegime a (proj tr) = true) :
    rtoProbeSince a (tr ++ [.lowerDeferred t y syn]) y = some t := by
  simp [rtoProbeSince, deferredRtoOrigin_snoc_lowerDeferred a tr t y syn hflight horigin, hprobe, Option.filter_some]

/-- Emitting the waiting segment keeps its original retransmission clock. -/
theorem deferredRtoOrigin_snoc_sent (a : Agreed) (tr : List (Entry Message))
    (x : Tx) (m : SendMore) :
    deferredRtoOrigin a (tr ++ [.sent x m]) = deferredRtoOrigin a tr := by
  unfold deferredRtoOrigin
  rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The retransmission and user-timeout clocks have separate start times
when the actual first send follows a lower-layer deferral. -/
theorem first_deferred_send_clocks (a : Agreed) (tr : List (Entry Message))
    (origin : DeferredSend) (x : Tx) (m : SendMore)
    (deferred : deferredRtoOrigin a tr = some origin)
    (physical : stalledSince a tr origin.seq = none)
    (stream : streamSend a (proj tr) x.seg = true)
    (position : occupies x.seg origin.seq = true) :
    ordinaryRtoStallSince a (tr ++ [.sent x m]) origin.seq = some origin.time ∧
      stalledSince a (tr ++ [.sent x m]) origin.seq = some x.t := by
  constructor
  · simp [ordinaryRtoStallSince, deferredRtoOrigin_snoc_sent, deferred]
  · unfold stalledSince at physical ⊢
    rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [physical]
    simp [stream, position]

/-- The active stall clock for a timeout-count profile. -/
def rtoStallSince (a : Agreed) (tr : List (Entry Message)) (y : UInt32) : Option Nat :=
  if zeroWindowRegime a (proj tr) then rtoProbeSince a tr y
  else ordinaryRtoStallSince a tr y

/-- Only a running stall with unanswered probes can add an R1 timeout. -/
def rtoCounts (a : Agreed) (tr : List (Entry Message)) (y : UInt32) : Bool :=
  (rtoStallSince a tr y).isSome &&
    !(zeroWindowRegime a (proj tr) && probesAnswered a (proj tr))

/-- A due timer has no effect on the oldest position that is waiting for
transmission or acknowledgment. -/
theorem earliestRtoPosition_snoc_timer (a : Agreed) (tr : List (Entry Message)) (t : Nat) :
    earliestRtoPosition a (tr ++ [.timerExpired t]) = earliestRtoPosition a tr := by
  have hp : proj (tr ++ [.timerExpired t]) = proj tr := by
    unfold proj
    rw [List.filterMap_append]
    exact List.append_nil _
  simp only [earliestRtoPosition, hp, deferredRtoOrigin_snoc_timer]

/-- Due retransmission timeouts during the current stall at SND.UNA.
A processed acknowledgment resets the probe stall while the window is zero.
A timer with neither an outstanding segment nor a first segment waiting
for the layer below does not count. -/
def retransmissionTimeouts (a : Agreed) (tr : List (Entry Message)) (y : UInt32) : Nat :=
  (prefixes tr).foldl (fun count (pre, e) =>
    let q := proj pre
    let qAfter := proj (pre ++ [e])
    if earliestRtoPosition a (pre ++ [e]) != some y then 0
    else match e with
    | .timerExpired _ => if rtoCounts a pre y then count + 1 else count
    | .received r _ =>
      if r.seg.header.flags.ack && r.d.action == .process &&
          (zeroWindowRegime a q || zeroWindowRegime a qAfter) then 0
      else count
    | _ => count) 0

/-- A due timeout counts once for the current stall. -/
theorem retransmissionTimeouts_snoc_timeout (a : Agreed) (tr : List (Entry Message))
    (y : UInt32) (t : Nat) :
    retransmissionTimeouts a (tr ++ [.timerExpired t]) y =
      if earliestRtoPosition a tr != some y then 0
      else if rtoCounts a tr y then retransmissionTimeouts a tr y + 1
      else retransmissionTimeouts a tr y := by
  unfold retransmissionTimeouts
  rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  rw [earliestRtoPosition_snoc_timer]

/-- Receiving an ACK can restart a zero-window stall and can advance the
first outstanding position. -/
theorem retransmissionTimeouts_snoc_received (a : Agreed) (tr : List (Entry Message))
    (y : UInt32) (r : Rx) (m : RecvMore) :
    retransmissionTimeouts a (tr ++ [.received r m]) y =
      if earliestRtoPosition a (tr ++ [.received r m]) != some y then 0
      else if r.seg.header.flags.ack && r.d.action == .process &&
          (zeroWindowRegime a (proj tr) || zeroWindowRegime a (proj (tr ++ [.received r m]))) then 0
      else retransmissionTimeouts a tr y := by
  unfold retransmissionTimeouts
  rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Sending a segment or delivering a report cannot add another timeout. -/
theorem retransmissionTimeouts_snoc_other (a : Agreed) (tr : List (Entry Message))
    (y : UInt32) (e : Entry Message)
    (ht : ∀ t, e ≠ .timerExpired t) (hr : ∀ r m, e ≠ .received r m) :
    retransmissionTimeouts a (tr ++ [e]) y =
      if earliestRtoPosition a (tr ++ [e]) != some y then 0
      else retransmissionTimeouts a tr y := by
  unfold retransmissionTimeouts
  rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases e with
  | timerExpired t => exact (ht t rfl).elim
  | received r m => exact (hr r m rfl).elim
  | _ => rfl

/-- Once the waiting position is actually sent, the same unacknowledged
position keeps the timeouts already counted while the layer below held it. -/
theorem retransmissionTimeouts_snoc_first_deferred_send (a : Agreed)
    (tr : List (Entry Message)) (y : UInt32) (x : Tx) (m : SendMore)
    (oldest : earliestOutstanding a (proj (tr ++ [.sent x m])) = some y) :
    retransmissionTimeouts a (tr ++ [.sent x m]) y = retransmissionTimeouts a tr y := by
  rw [retransmissionTimeouts_snoc_other a tr y (.sent x m)
    (by intro t impossible; cases impossible) (by intro r n impossible; cases impossible)]
  simp [earliestRtoPosition, oldest]

/-- A position without any active retransmission stall has a zero count. -/
theorem retransmissionTimeouts_of_no_position (a : Agreed) (tr : List (Entry Message))
    (y : UInt32) (inactive : earliestRtoPosition a tr ≠ some y) :
    retransmissionTimeouts a tr y = 0 := by
  induction tr using List.reverseRecOn with
  | nil => rfl
  | append_singleton init e _ =>
    unfold retransmissionTimeouts
    rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [inactive]

/-- Arming a first send leaves the expiry count at zero. -/
theorem retransmissionTimeouts_snoc_lowerDeferred (a : Agreed) (tr : List (Entry Message))
    (t : Nat) (y : UInt32) (syn : Bool)
    (hflight : earliestOutstanding a (proj tr) = none) (horigin : deferredRtoOrigin a tr = none) :
    retransmissionTimeouts a (tr ++ [.lowerDeferred t y syn]) y = 0 := by
  have inactive : earliestRtoPosition a tr ≠ some y := by
    simp [earliestRtoPosition, hflight, horigin]
  rw [retransmissionTimeouts_snoc_other a tr y (.lowerDeferred t y syn)
    (by intro _ different; cases different) (by intro _ _ different; cases different),
    retransmissionTimeouts_of_no_position a tr y inactive]
  simp

/- RFC 9293 §3.8.3, verbatim:

  (b)  When the number of transmissions of the same segment reaches or
       exceeds threshold R1, pass negative advice (see Section 3.3.1.4
       of [19]) to the IP layer, to trigger dead-gateway diagnosis.

  (c)  When the number of transmissions of the same segment reaches a
       threshold R2 greater than R1, close the connection.
-/

/-- The threshold is reached at time `now` for position `y` (§3.8.3 (b),
(c)): "When the number of transmissions of the same segment reaches or
exceeds threshold R1"; "reaches a threshold R2". For zero-window probes,
only transmissions since the last processed ACK count (MUST-37). For
time-based thresholds outside zero-window probing, elapsed time is measured
from `stalledSince` (reset when `SND.UNA` advances). -/
def reached (a : Agreed) (tr : List (Entry Message)) (y : UInt32) (now : Nat) : Threshold → Bool
  | .count n => decide (n ≤ (effectiveTransmissions a tr y).1)
  | .elapsed ms => (rtoStallSince a tr y).any fun f => decide (f + ms ≤ now)
  | .timeouts n => decide (n ≤ retransmissionTimeouts a tr y)
  | .timeoutsAndElapsed n ms =>
    decide (n ≤ retransmissionTimeouts a tr y) &&
      (rtoStallSince a tr y).any fun f => decide (f + ms ≤ now)
  | .both b c => reached a tr y now b && reached a tr y now c

/-- Both thresholds are reached. -/
theorem reached_both (a : Agreed) (tr : List (Entry Message)) (y : UInt32) (now : Nat)
    (b c : Threshold) :
    reached a tr y now (.both b c) = (reached a tr y now b && reached a tr y now c) := rfl

/-- The elapsed component still uses the original stall clock when R2
also requires the R1 timeout count. -/
theorem reached_timeoutsAndElapsed (a : Agreed) (tr : List (Entry Message))
    (y : UInt32) (now n ms : Nat) :
    reached a tr y now (.timeoutsAndElapsed n ms) =
      (reached a tr y now (.timeouts n) && reached a tr y now (.elapsed ms)) := rfl

/-- Before acknowledgment of the local SYN, elapsed retransmission time
comes from the ordinary stall clock, whatever window the peer offered. -/
theorem reached_elapsed_of_syn_unacked (a : Agreed) (tr : List (Entry Message))
    (y : UInt32) (now ms : Nat) (hsyn : (sndState a (proj tr)).synAcked = false) :
    reached a tr y now (.elapsed ms) =
      (ordinaryRtoStallSince a tr y).any (fun first => decide (first + ms ≤ now)) := by
  simp [reached, rtoStallSince, zeroWindowRegime, hsyn]

/- RFC 9293 §3.8.3, verbatim:

  An attempt to open a TCP connection could fail with excessive
  retransmissions of the SYN segment or by receipt of a RST segment or
  an ICMP Port Unreachable.  SYN retransmissions MUST be handled in the
  general way just described for data retransmissions, including
  notification of the application layer.

  However, the values of R1 and R2 may be different for SYN and data
  segments.  In particular, R2 for a SYN segment MUST be set large
  enough to provide retransmission of the segment for at least 3
  minutes (MUST-23).  The application can close the connection (i.e.,
  give up on the open attempt) sooner, of course.
-/

/-- One step past a threshold, in its own units: the next transmission, the
next timeout, the next millisecond. -/
def r1Past : Threshold → Threshold
  | .count n => .count (n + 1)
  | .elapsed ms => .elapsed (ms + 1)
  | .timeouts n => .timeouts (n + 1)
  | .timeoutsAndElapsed n ms => .timeoutsAndElapsed (n + 1) (ms + 1)
  | .both b c => .both (r1Past b) (r1Past c)

/-- Keep R2 strictly beyond R1 (RFC 9293 §3.8.3 (c): "a threshold R2
greater than R1"), for every pair of units. The effective R2 is reached only
when the user's R2 is reached and R1 has been passed in its own units
(`r1Past`): one more transmission, timeout or millisecond. In one unit that
is the larger of the two; timeouts and elapsed time combine in
`timeoutsAndElapsed`; any other pair is `both`. So an elapsed R2 following an
R1 of `n` retransmission timeouts needs `n + 1` timeouts and its time, and the
negative advice owed at R1 (§3.8.3 (b)) comes before the close, even when the
user's R2 time is shorter than the time R1 takes. -/
def r2AboveR1 (r1 : Threshold) : Option Threshold → Option Threshold
  | none => none
  | some r2 =>
    match r1, r2 with
    | .count n1, .count n2 => some (.count (max n2 (n1 + 1)))
    | .elapsed m1, .elapsed m2 => some (.elapsed (max m2 (m1 + 1)))
    | .timeouts n1, .timeouts n2 => some (.timeouts (max n2 (n1 + 1)))
    | .timeouts n, .elapsed ms => some (.timeoutsAndElapsed (n + 1) ms)
    | .elapsed m, .timeouts n => some (.timeoutsAndElapsed n (m + 1))
    | .timeouts n1, .timeoutsAndElapsed n2 ms => some (.timeoutsAndElapsed (max n2 (n1 + 1)) ms)
    | .elapsed m1, .timeoutsAndElapsed n ms => some (.timeoutsAndElapsed n (max ms (m1 + 1)))
    | .timeoutsAndElapsed n1 m1, .timeouts n2 =>
      some (.timeoutsAndElapsed (max n2 (n1 + 1)) (m1 + 1))
    | .timeoutsAndElapsed n1 m1, .elapsed m2 =>
      some (.timeoutsAndElapsed (n1 + 1) (max m2 (m1 + 1)))
    | .timeoutsAndElapsed n1 m1, .timeoutsAndElapsed n2 m2 =>
      some (.timeoutsAndElapsed (max n2 (n1 + 1)) (max m2 (m1 + 1)))
    | r1, r2 => some (.both r2 (r1Past r1))

theorem reached_count_mono {a : Agreed} {tr : List (Entry Message)} {y : UInt32} {now n n' : Nat}
    (hle : n' ≤ n) (h : reached a tr y now (.count n) = true) :
    reached a tr y now (.count n') = true := by
  simp only [reached, decide_eq_true_eq] at h ⊢
  omega

theorem reached_timeouts_mono {a : Agreed} {tr : List (Entry Message)} {y : UInt32}
    {now n n' : Nat} (hle : n' ≤ n) (h : reached a tr y now (.timeouts n) = true) :
    reached a tr y now (.timeouts n') = true := by
  simp only [reached, decide_eq_true_eq] at h ⊢
  omega

theorem reached_elapsed_mono {a : Agreed} {tr : List (Entry Message)} {y : UInt32}
    {now m m' : Nat} (hle : m' ≤ m) (h : reached a tr y now (.elapsed m) = true) :
    reached a tr y now (.elapsed m') = true := by
  simp only [reached, Option.any_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨f, hf, hle'⟩ := h
  exact ⟨f, hf, by omega⟩

/-- Whenever the effective R2 is reached, the user's R2 is reached and R1
has been passed in its own units: R2 is greater than R1 for every pair of
units. -/
theorem reached_of_r2AboveR1 {a : Agreed} {tr : List (Entry Message)} {y : UInt32} {now : Nat}
    {r1 r2 e : Threshold} (h : r2AboveR1 r1 (some r2) = some e)
    (hr : reached a tr y now e = true) :
    reached a tr y now r2 = true ∧ reached a tr y now (r1Past r1) = true := by
  cases r1 <;> cases r2 <;> simp only [r2AboveR1, Option.some.injEq] at h <;> subst h <;>
    simp only [r1Past, reached_timeoutsAndElapsed, reached_both, Bool.and_eq_true] at hr ⊢ <;>
    refine ⟨?_, ?_⟩ <;>
    first
    | exact hr.1
    | exact hr.2
    | exact reached_count_mono (by omega) hr
    | exact reached_timeouts_mono (by omega) hr
    | exact reached_elapsed_mono (by omega) hr
    | exact reached_timeouts_mono (by omega) hr.1
    | exact reached_elapsed_mono (by omega) hr.2
    | exact ⟨reached_timeouts_mono (by omega) hr.1, reached_elapsed_mono (by omega) hr.2⟩

/-- R1 and R2 for position `y`: the SYN's, or the data's, keeping R2 strictly
greater than R1 per RFC 9293 §3.8.3 (c). -/
def thresholds (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) (y : UInt32) :
    Threshold × Option Threshold :=
  let st := sndState a (proj tr)
  let deferredSyn := (deferredRtoOrigin a tr).any fun origin => origin.seq == y && origin.syn
  if (st.iss == some y || deferredSyn) && !st.synAcked then
    (cfg.r1Syn, r2AboveR1 cfg.r1Syn cfg.r2Syn)
  else (cfg.r1, r2AboveR1 cfg.r1 (r2Now cfg tr))

/- RFC 9293 §3.8.3, verbatim:

  Excessive retransmission of the same segment by a TCP endpoint
  indicates some failure of the remote host or the internetwork path.
  This failure may be of short or long duration.  The following
  procedure MUST be used to handle excessive retransmissions of data
  segments (MUST-20):

  (a)  There are two thresholds R1 and R2 measuring the amount of
       retransmission that has occurred for the same segment.  R1 and
       R2 might be measured in time units or as a count of
       retransmissions (with the current RTO and corresponding backoffs
       as a conversion factor, if needed).

  (b)  When the number of transmissions of the same segment reaches or
       exceeds threshold R1, pass negative advice (see Section 3.3.1.4
       of [19]) to the IP layer, to trigger dead-gateway diagnosis.

  (c)  When the number of transmissions of the same segment reaches a
       threshold R2 greater than R1, close the connection.

  (d)  An application MUST (MUST-21) be able to set the value for R2
       for a particular connection.  For example, an interactive
       application might set R2 to "infinity", giving the user control
       over when to disconnect.

  (e)  TCP implementations SHOULD inform the application of the
       delivery problem (unless such information has been disabled by
       the application; see the "Asynchronous Reports" section
       (Section 3.9.1.8)), when R1 is reached and before R2 (SHLD-9).
       This will allow a remote login application program to inform the
       user, for example.
-/

/- RFC 9293 §3.9.1.8, verbatim:

  There MUST be a mechanism for reporting soft TCP error conditions to
  the application (MUST-47).  Generically, we assume this takes the
  form of an application-supplied ERROR_REPORT routine that may be
  upcalled asynchronously from the transport layer:

     ERROR_REPORT(local connection name, reason, subreason)

  The precise encoding of the reason and subreason parameters is not
  specified here.  However, the conditions that are reported
  asynchronously to the application MUST include:

  *  ICMP error message arrived (see Section 3.9.2.2 for description of
     handling each ICMP message type since some message types need to
     be suppressed from generating reports to the application)

  *  Excessive retransmissions (see Section 3.8.3)

  *  Urgent pointer advance (see Section 3.8.5)
-/

/-- Index `k < j` belongs to the same uninterrupted retransmission stall of
position `y` as index `j`: `y` remained continuously outstanding with unchanged
`SND.UNA` from `k` through `j`, and no processed zero-window ACK reset the
probe stall between `k` and `j`. The zero window is the effective one, read as
`stalledSince`, `deferredRtoOrigin` and `retransmissionTimeouts` read it
(`zeroWindowRegime`): it resets the stall only once our SYN is acknowledged.

RFC 9293 §3.8.3 (b) requires negative advice on every retransmission at or past
R1, whereas §3.8.3 (e) requires informing the application of the delivery
problem once R1 is reached and before R2 (matching `DeliveryReportOk`). -/
def sameStall (a : Agreed) (tr : List (Entry Message)) (y : UInt32) (k j : Nat) : Prop :=
  k < j ∧
  (∀ l, k ≤ l → l ≤ j →
    outstanding (sndState a (proj (tr.take l))) y = true ∧
    (sndState a (proj (tr.take l))).una = (sndState a (proj (tr.take j))).una) ∧
  (∀ l r m, k ≤ l → l < j → tr[l]? = some (.received r m) →
    r.seg.header.flags.ack = true → r.d.action = .process →
    zeroWindowRegime a (proj (tr.take l)) = false ∧
    zeroWindowRegime a (proj (tr.take (l + 1))) = false)

/-- A report on a first segment held by the lower layer (a SYN or data)
belongs to the same retry stall across its first wire send: the timeouts
counted while it was held carry across that send
(`retransmissionTimeouts_snoc_first_deferred_send`), so the stall is one.
Every intervening prefix must still have that oldest position and handoff
clock. As in `sameStall`, a processed ACK in the zero-window regime
(`zeroWindowRegime`) ends the stall. -/
def sameDeferredSynStall (a : Agreed) (tr : List (Entry Message))
    (y : UInt32) (k j : Nat) : Prop :=
  k < j ∧
  (∃ origin, deferredRtoOrigin a (tr.take k) = some origin ∧ origin.seq = y ∧
    ∀ l, k ≤ l → l ≤ j →
      earliestRtoPosition a (tr.take l) = some y ∧
      ordinaryRtoStallSince a (tr.take l) y = some origin.time) ∧
  (∀ l r m, k ≤ l → l < j → tr[l]? = some (.received r m) →
    r.seg.header.flags.ack = true → r.d.action = .process →
    zeroWindowRegime a (proj (tr.take l)) = false ∧
    zeroWindowRegime a (proj (tr.take (l + 1))) = false)

/-- R1 can retain the report for an uninterrupted physical or deferred first-segment stall. -/
def sameR1Stall (a : Agreed) (tr : List (Entry Message)) (y : UInt32) (k j : Nat) : Prop :=
  sameStall a tr y k j ∨ sameDeferredSynStall a tr y k j

theorem sameR1Stall_of_take_eq (a : Agreed) (before after : List (Entry Message))
    (y : UInt32) (k j : Nat) (same : before.take j = after.take j)
    (stall : sameR1Stall a before y k j) : sameR1Stall a after y k j := by
  have takeEq (i : Nat) (within : i ≤ j) : after.take i = before.take i := by
    have taken := congrArg (fun history : List (Entry Message) => history.take i) same.symm
    simpa only [List.take_take, Nat.min_eq_left within] using taken
  have entry (i : Nat) (within : i < j) : after[i]? = before[i]? := by
    have selected := congrArg (fun history : List (Entry Message) => history[i]?) same.symm
    simpa only [List.getElem?_take_of_lt within] using selected
  rcases stall with ⟨order, sent, window⟩ | ⟨order, ⟨origin, selected, position, active⟩, window⟩
  · refine Or.inl ⟨order, ?_, ?_⟩
    · intro i later earlier
      rw [takeEq i earlier, ← same]
      exact sent i later earlier
    · intro i rx m later earlier received ack accepted
      rw [takeEq i (Nat.le_of_lt earlier), takeEq (i + 1) (by omega)]
      exact window i rx m later earlier ((entry i earlier).symm.trans received) ack accepted
  · refine Or.inr ⟨order, ⟨origin, ?_, position, ?_⟩, ?_⟩
    · rw [takeEq k (Nat.le_of_lt order)]
      exact selected
    · intro i later earlier
      rw [takeEq i earlier]
      exact active i later earlier
    · intro i rx m later earlier received ack accepted
      rw [takeEq i (Nat.le_of_lt earlier), takeEq (i + 1) (by omega)]
      exact window i rx m later earlier ((entry i earlier).symm.trans received) ack accepted

/-- RFC 9293 §3.8.3: "The following procedure MUST be used to handle
excessive retransmissions of data segments (MUST-20): ... (b) When the
number of transmissions of the same segment reaches or exceeds threshold
R1, pass negative advice (see Section 3.3.1.4 of [19]) to the IP layer, to
trigger dead-gateway diagnosis." "(e) TCP implementations SHOULD inform the
application of the delivery problem (unless such information has been disabled
by the application; see the "Asynchronous Reports" section (Section 3.9.1.8)),
when R1 is reached and before R2 (SHLD-9)." "SYN retransmissions MUST be
handled in the general way just described for data retransmissions, including
notification of the application layer" (RFC 9293 §3.8.3). RFC 9293 §3.9.1.8:
"the conditions that are reported asynchronously to the application MUST
include: ... Excessive retransmissions (see Section 3.8.3)" (MUST-47). RFC
9293 §3.8.6.1 (MUST-37): answered zero-window probes do not represent delivery
failure.

Once R1 is reached for a segment (not answered zero-window probes), before each
subsequent transmission negative advice has gone to IP, and the application has
been informed at least once during the current stall when an expiry of the stall
reached R1 while reports were on (the application can disable reports,
§3.9.1.8; a report owed when they are switched on goes at the next expiry).

The first <SYN,ACK> is not a transmission of the SYN: §3.8.3 (b) counts
"transmissions of the same segment", and the <SYN,ACK> that answers a crossing
SYN (§3.5, simultaneous open) is another segment at the SYN's sequence number
(as in `RetransmitTimingOk`). -/
def R1Ok (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i j x m z n y, i < j → tr[i]? = some (.sent x m) → tr[j]? = some (.sent z n) →
    streamSend a (proj (tr.take i)) x.seg = true → occupies x.seg y = true →
    streamSend a (proj (tr.take j)) z.seg = true → occupies z.seg y = true →
    ¬ (z.seg.isSynAck = true ∧ (sndState a (proj (tr.take j))).iss = some y ∧
      (ourSyns (proj (tr.take j))).any (·.isSynAck) = false) →
    reached a (tr.take j) y z.t (thresholds cfg a (tr.take j) y).1 = true →
    probesAnswered a (proj (tr.take j)) = false →
    (∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
      streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false) →
    (∃ k t, i < k ∧ k < j ∧ tr[k]? = some (.negativeAdvice t)) ∧
    (∀ k₀ t₀, sameR1Stall a tr y k₀ j → tr[k₀]? = some (.timerExpired t₀) →
      reached a (tr.take (k₀ + 1)) y t₀ (thresholds cfg a (tr.take (k₀ + 1)) y).1 = true →
      reportsOn cfg (tr.take k₀) = true →
      ∃ k t, sameR1Stall a tr y k j ∧
        reached a (tr.take k) y t (thresholds cfg a (tr.take k) y).1 = true ∧
        tr[k]? = some (.report t .excessiveRetransmission))

/-- `R1Ok`'s report clause for the send at `j` reads only the log before `j`. -/
theorem r1Report_of_take_eq {cfg : EndpointConfig} {a : Agreed} {tr tr' : List (Entry Message)}
    {y : UInt32} {j : Nat} (same : tr.take j = tr'.take j)
    (h : ∀ k₀ t₀, sameR1Stall a tr y k₀ j → tr[k₀]? = some (.timerExpired t₀) →
      reached a (tr.take (k₀ + 1)) y t₀ (thresholds cfg a (tr.take (k₀ + 1)) y).1 = true →
      reportsOn cfg (tr.take k₀) = true →
      ∃ k t, sameR1Stall a tr y k j ∧
        reached a (tr.take k) y t (thresholds cfg a (tr.take k) y).1 = true ∧
        tr[k]? = some (.report t .excessiveRetransmission)) :
    ∀ k₀ t₀, sameR1Stall a tr' y k₀ j → tr'[k₀]? = some (.timerExpired t₀) →
      reached a (tr'.take (k₀ + 1)) y t₀ (thresholds cfg a (tr'.take (k₀ + 1)) y).1 = true →
      reportsOn cfg (tr'.take k₀) = true →
      ∃ k t, sameR1Stall a tr' y k j ∧
        reached a (tr'.take k) y t (thresholds cfg a (tr'.take k) y).1 = true ∧
        tr'[k]? = some (.report t .excessiveRetransmission) := by
  have takeEq (i : Nat) (within : i ≤ j) : tr'.take i = tr.take i := by
    have taken := congrArg (fun history : List (Entry Message) => history.take i) same.symm
    simpa only [List.take_take, Nat.min_eq_left within] using taken
  have entry (i : Nat) (within : i < j) : tr'[i]? = tr[i]? := by
    have selected := congrArg (fun history : List (Entry Message) => history[i]?) same.symm
    simpa only [List.getElem?_take_of_lt within] using selected
  intro k₀ t₀ stall₀ timer₀ hit₀ enabled
  have earlier₀ : k₀ < j := stall₀.elim (·.1) (·.1)
  rw [takeEq k₀ (Nat.le_of_lt earlier₀)] at enabled
  rw [takeEq (k₀ + 1) earlier₀] at hit₀
  rw [entry k₀ earlier₀] at timer₀
  obtain ⟨k, t, continuity, hit, reported⟩ :=
    h k₀ t₀ (sameR1Stall_of_take_eq a tr' tr y k₀ j same.symm stall₀) timer₀ hit₀ enabled
  have earlier : k < j := continuity.elim (·.1) (·.1)
  exact ⟨k, t, sameR1Stall_of_take_eq a tr tr' y k j same continuity,
    by rwa [takeEq k (Nat.le_of_lt earlier)], by rwa [entry k earlier]⟩

private theorem index_before_snoc {α : Type} {tr : List α} {e x : α} {i : Nat}
    (seen : (tr ++ [e])[i]? = some x) (different : e ≠ x) : i < tr.length := by
  by_contra outside
  have available := (List.getElem?_eq_some_iff.mp seen).1
  have terminal : i = tr.length := by
    simp only [List.length_append, List.length_cons, List.length_nil] at available
    omega
  subst i
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at seen
  exact different (Option.some.inj seen)

/-- An entry other than a physical send adds no new R1 obligation. -/
theorem r1Ok_snoc_nonSend (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message))
    (e : Entry Message) (notSend : ∀ tx m, e ≠ .sent tx m)
    (ok : R1Ok cfg a tr) : R1Ok cfg a (tr ++ [e]) := by
  intro i j x m z n y order first retry firstSend firstOccupies secondSend secondOccupies
    notFirstSynAck reachedR1 unanswered previous
  have retryBound := index_before_snoc retry (notSend z n)
  have firstBound : i < tr.length := Nat.lt_trans order retryBound
  have firstPrefix : (tr ++ [e]).take i = tr.take i :=
    List.take_append_of_le_length (Nat.le_of_lt firstBound)
  have retryPrefix : (tr ++ [e]).take j = tr.take j :=
    List.take_append_of_le_length (Nat.le_of_lt retryBound)
  rw [firstPrefix] at firstSend
  rw [retryPrefix] at secondSend notFirstSynAck reachedR1 unanswered
  rw [List.getElem?_append_left firstBound] at first
  rw [List.getElem?_append_left retryBound] at retry
  have clean : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
      streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false := by
    intro k later earlier w o selected sent
    have inside := Nat.lt_trans earlier retryBound
    have selected' : (tr ++ [e])[k]? = some (.sent w o) := by
      rwa [List.getElem?_append_left inside]
    apply previous k later earlier w o selected'
    rwa [List.take_append_of_le_length (Nat.le_of_lt inside)]
  obtain ⟨advice, reports⟩ := ok i j x m z n y order first retry firstSend firstOccupies
    secondSend secondOccupies notFirstSynAck reachedR1 unanswered clean
  refine ⟨?_, ?_⟩
  · obtain ⟨k, t, later, earlier, advised⟩ := advice
    exact ⟨k, t, later, earlier, by rwa [List.getElem?_append_left (Nat.lt_trans earlier retryBound)]⟩
  · intro k₀ t₀ stall₀ timer₀ hit₀ enabled
    have earlier₀ : k₀ < j := stall₀.elim (·.1) (·.1)
    have inside₀ := Nat.lt_trans earlier₀ retryBound
    rw [List.take_append_of_le_length (Nat.le_of_lt inside₀)] at enabled
    rw [List.take_append_of_le_length (Nat.succ_le_of_lt inside₀)] at hit₀
    rw [List.getElem?_append_left inside₀] at timer₀
    obtain ⟨k, t, continuity, hit, reported⟩ := reports k₀ t₀
      (sameR1Stall_of_take_eq a (tr ++ [e]) tr y k₀ j retryPrefix stall₀) timer₀ hit₀ enabled
    have earlier : k < j := continuity.elim (·.1) (·.1)
    have inside := Nat.lt_trans earlier retryBound
    exact ⟨k, t, sameR1Stall_of_take_eq a tr (tr ++ [e]) y k j retryPrefix.symm continuity,
      by rwa [List.take_append_of_le_length (Nat.le_of_lt inside)],
      by rwa [List.getElem?_append_left inside]⟩

/- RFC 9293 §3.8.6.1, verbatim:

  A TCP implementation MAY keep its offered receive window closed
  indefinitely (MAY-8).  As long as the receiving TCP peer continues to
  send acknowledgments in response to the probe segments, the sending
  TCP peer MUST allow the connection to stay open (MUST-37).  This
  enables TCP to function in scenarios such as the "printer ran out of
  paper" situation described in Section 4.2.2.17 of [19].  The behavior
  is subject to the implementation's resource management concerns, as
  noted in [41].
-/

/- RFC 9293 §3.8.3, verbatim:

  (c)  When the number of transmissions of the same segment reaches a
       threshold R2 greater than R1, close the connection.
-/

/- RFC 9293 §3.8.6.1, verbatim:

  A TCP implementation MAY keep its offered receive window closed
  indefinitely (MAY-8).  As long as the receiving TCP peer continues to
  send acknowledgments in response to the probe segments, the sending
  TCP peer MUST allow the connection to stay open (MUST-37).  This
  enables TCP to function in scenarios such as the "printer ran out of
  paper" situation described in Section 4.2.2.17 of [19].  The behavior
  is subject to the implementation's resource management concerns, as
  noted in [41].
-/

/-- Evaluate the R2 threshold at the expiry itself. The current timeout
contributes to a timeout-count threshold. -/
def r2ReachedAtTimeout (a : Agreed) (tr : List (Entry Message)) (y : UInt32)
    (t : Nat) (r2 : Threshold) : Bool :=
  match r2 with
  | .timeouts _ | .timeoutsAndElapsed _ _ => reached a (tr ++ [.timerExpired t]) y t r2
  | .count _ | .elapsed _ => reached a tr y t r2
  | .both b c => r2ReachedAtTimeout a tr y t b && r2ReachedAtTimeout a tr y t c

/-- A retransmission timeout leaves both elapsed clocks unchanged while the
position is still outstanding. -/
theorem reached_elapsed_snoc_timeout (a : Agreed) (tr : List (Entry Message))
    (y : UInt32) (t ms : Nat)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    reached a (tr ++ [.timerExpired t]) y t (.elapsed ms) = reached a tr y t (.elapsed ms) := by
  have hp : proj (tr ++ [.timerExpired t]) = proj tr := by
    unfold proj
    rw [List.filterMap_append]
    exact List.append_nil _
  have hs : stalledSince a (tr ++ [.timerExpired t]) y = stalledSince a tr y := by
    unfold stalledSince
    rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rw [hp, hout]
    rfl
  have hz : probeTransmissions a (tr ++ [.timerExpired t]) y = probeTransmissions a tr y := by
    unfold probeTransmissions
    rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rw [hp, hout]
    rfl
  simp only [reached, rtoStallSince, ordinaryRtoStallSince, rtoProbeSince, hp, hs, hz,
    deferredRtoOrigin_snoc_timer]

/-- At an outstanding position the current RTO contributes exactly one to
the R2 count unless a zero-window probe is still waiting to be started. -/
theorem r2ReachedAtTimeout_timeoutsAndElapsed (a : Agreed) (tr : List (Entry Message))
    (y : UInt32) (t n ms : Nat)
    (holdest : earliestRtoPosition a tr = some y) :
    r2ReachedAtTimeout a tr y t (.timeoutsAndElapsed n ms) =
      (decide (n ≤ if rtoCounts a tr y then
          retransmissionTimeouts a tr y + 1 else retransmissionTimeouts a tr y) &&
        reached a (tr ++ [.timerExpired t]) y t (.elapsed ms)) := by
  simp [r2ReachedAtTimeout, reached, retransmissionTimeouts_snoc_timeout, holdest]

/-- An owed standalone ACK can pass a blocked SYN,ACK only while the oldest
outstanding position is ISS and the configured R2 threshold is reached. -/
def RetryAckThresholdOk (cfg : EndpointConfig) (a : Agreed) (before : List (Entry Message))
    (x : Tx) : Prop :=
  let wire := proj before
  retryAckForm a wire x.seg (owedReplies a wire) = true →
    ∃ y threshold, (sndState a wire).iss = some y ∧ earliestRtoPosition a before = some y ∧
      (thresholds cfg a before y).2 = some threshold ∧ reached a before y x.t threshold = true ∧
      probesAnswered a wire = false

theorem Replies.retryAckThreshold_of_nonStream {M : Type} {cfg a} {tr : List (Entry M)} {x : Tx}
    (nonStream : streamSend a (proj tr) x.seg = false) : RetryAckThresholdOk cfg a tr x := by
  dsimp only [RetryAckThresholdOk]
  intro form
  cases queue : owedReplies a (proj tr) with
  | nil => rw [queue] at form; cases form
  | cons head rest =>
    rw [queue] at form
    have bare := (Replies.retryAckForm_cons.mp form).2.1
    simp only [bareAck, Bool.and_eq_true, Bool.not_eq_true', and_assoc] at bare
    obtain ⟨_, _, _, rst, _, keep⟩ := bare
    simp [streamSend, rst, keep] at nonStream

/-- RFC 9293 §3.8.3: "(c) When the number of transmissions of the same
segment reaches a threshold R2 greater than R1, close the connection." Once
R2 is reached, the segment is not transmitted again; when the timer next
expires the connection is closed in the response to that expiry
(`inResponse`). RFC 9293 §3.8.6.1: "As long as the
receiving TCP peer continues to send acknowledgments in response to the
probe segments, the sending TCP peer MUST allow the connection to stay open
(MUST-37)", so answered probes do not close it.

The first <SYN,ACK> is not a transmission of the SYN (as in `R1Ok` and
`RetransmitTimingOk`): the <SYN,ACK> that answers a crossing SYN (§3.10.7.3,
"form a SYN,ACK segment ... and send it") goes whatever R2 says, and the
connection closes at the next expiry. -/
def R2Ok (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  (∀ j z n, tr[j]? = some (.sent z n) → streamSend a (proj (tr.take j)) z.seg = true →
    ∀ y, occupies z.seg y = true → outstanding (sndState a (proj (tr.take j))) y = true →
    ¬ (z.seg.isSynAck = true ∧ (sndState a (proj (tr.take j))).iss = some y ∧
      (ourSyns (proj (tr.take j))).any (·.isSynAck) = false) →
    ∀ r2, (thresholds cfg a (tr.take j) y).2 = some r2 →
      (match r2 with
       | .count n => (effectiveTransmissions a (tr.take j) y).1 < n
       | .elapsed _ | .timeouts _ | .timeoutsAndElapsed _ _ | .both _ _ =>
         reached a (tr.take j) y z.t r2 = false) ∨
      probesAnswered a (proj (tr.take j)) = true) ∧
  (∀ i t, tr[i]? = some (.timerExpired t) → i + 1 < tr.length →
    ∀ y, earliestRtoPosition a (tr.take i) = some y →
    ∀ r2, (thresholds cfg a (tr.take i) y).2 = some r2 → r2ReachedAtTimeout a (tr.take i) y t r2 = true →
    probesAnswered a (proj (tr.take i)) = false →
    ∃ k t', inResponse tr i k = true ∧
      (tr[k]? = some (.wire (.closed t' .timeout)) ∨
        (relistens a (proj (tr.take i)) = true ∧
          tr[k]? = some (.wire (.closed t' .toListenTimeout))))) ∧
  (∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x _ => RetryAckThresholdOk cfg a pe.1 x
    | _ => True)

/-- A threshold expiry at the end of the trace still needs its response. -/
abbrev NoPendingR2Timeout (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i t, tr[i]? = some (.timerExpired t) →
      ∀ y, earliestRtoPosition a (tr.take i) = some y →
      ∀ r2, (thresholds cfg a (tr.take i) y).2 = some r2 →
        r2ReachedAtTimeout a (tr.take i) y t r2 = true → probesAnswered a (proj (tr.take i)) = false →
        i + 1 < tr.length

/-- Appending a non-stream event preserves R2 when each earlier threshold timeout already has its response. -/
theorem R2Ok.snoc_nonStream {cfg a} {tr : List (Entry Message)} {e : Entry Message}
    (ok : R2Ok cfg a tr) (nonStream : ∀ x m, e = .sent x m → streamSend a (proj tr) x.seg = false)
    (responded : NoPendingR2Timeout cfg a tr) : R2Ok cfg a (tr ++ [e]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j x m seen stream
    by_cases before : j < tr.length
    · rw [List.getElem?_append_left before] at seen
      rw [List.take_append_of_le_length before.le] at stream ⊢
      exact ok.1 j x m seen stream
    · have bound := (List.getElem?_eq_some_iff.mp seen).1
      simp only [List.length_append, List.length_singleton] at bound
      obtain rfl : j = tr.length := by omega
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        Option.some.injEq] at seen
      rw [List.take_left, nonStream x m seen] at stream
      cases stream
  · intro i t timer following y oldest threshold chosen hit unanswered
    have before : i < tr.length := by simpa using following
    rw [List.getElem?_append_left before] at timer
    rw [List.take_append_of_le_length before.le] at oldest chosen hit unanswered
    have next := responded i t timer y oldest threshold chosen hit unanswered
    obtain ⟨k, date, during, response⟩ := ok.2.1 i t timer next y oldest threshold chosen hit unanswered
    have bound : k < tr.length := by
      rcases response with closed | ⟨_, closed⟩ <;> exact (List.getElem?_eq_some_iff.mp closed).1
    refine ⟨k, date, ?_⟩
    rw [inResponse_append _ _ _ _ bound.le, List.getElem?_append_left bound,
      List.take_append_of_le_length before.le]
    exact ⟨during, response⟩
  · intro pe member
    rw [prefixes_append_singleton, List.mem_append, List.mem_singleton] at member
    rcases member with old | rfl
    · exact ok.2.2 pe old
    · cases e with
      | sent x m => exact Replies.retryAckThreshold_of_nonStream (nonStream x m rfl)
      | _ => trivial

theorem R2Ok.snoc_nonSend {cfg a} {tr : List (Entry Message)} {e : Entry Message}
    (ok : R2Ok cfg a tr) (noSend : ∀ x m, e ≠ .sent x m) (responded : NoPendingR2Timeout cfg a tr) :
    R2Ok cfg a (tr ++ [e]) :=
  ok.snoc_nonStream (fun x m same => (noSend x m same).elim) responded

/- RFC 9293 §3.8.4, verbatim:

  It is extremely important to remember that ACK segments that contain
  no data are not reliably transmitted by TCP.  Consequently, if a
  keep-alive mechanism is implemented it MUST NOT interpret failure to
  respond to any specific probe as a dead connection (MUST-29).
-/

/-- The number of keep-alives sent since the last processed segment received
(RFC 9293 §3.8.4 MUST-26: only processed data/ACK segments reset keep-alive
liveness; rejected/dropped segments do not). -/
def keepAlivesUnanswered (a : Agreed) (p : List Event) : Nat :=
  ((withPrefix p).foldl (fun n pe => match pe.2 with
    | .sent x => if keepAliveForm (sndState a pe.1) x.seg then n + 1 else n
    | .received r => if r.d.action == .process then 0 else n
    | _ => n) 0)

/-- The time of the most recent unanswered keep-alive probe since the last
processed segment received, if any (RFC 9293 §3.8.4, MUST-26, MUST-29). -/
def lastKeepAliveTime (a : Agreed) (p : List Event) : Option Nat :=
  ((withPrefix p).foldl (fun t pe => match pe.2 with
    | .sent x => if keepAliveForm (sndState a pe.1) x.seg then some x.t else t
    | .received r => if r.d.action == .process then none else t
    | _ => t) none)

/- RFC 9293 §3.8.3, verbatim:

  (c)  When the number of transmissions of the same segment reaches a
       threshold R2 greater than R1, close the connection.
-/

/- RFC 9293 §3.8.3, verbatim:

  However, the values of R1 and R2 may be different for SYN and data
  segments.  In particular, R2 for a SYN segment MUST be set large
  enough to provide retransmission of the segment for at least 3
  minutes (MUST-23).  The application can close the connection (i.e.,
  give up on the open attempt) sooner, of course.
-/

/- RFC 9293 §3.9.1.1, verbatim:

  The timeout, if present, permits the caller to set up a timeout for
  all data submitted to TCP.  If data is not successfully delivered to
  the destination within the timeout period, the TCP endpoint will
  abort the connection.  The present global default is five minutes.
-/

/- RFC 9293 §3.8.4, verbatim:

  It is extremely important to remember that ACK segments that contain
  no data are not reliably transmitted by TCP.  Consequently, if a
  keep-alive mechanism is implemented it MUST NOT interpret failure to
  respond to any specific probe as a dead connection (MUST-29).
-/

/- RFC 9293 §3.8.6.1, verbatim:

  A TCP implementation MAY keep its offered receive window closed
  indefinitely (MAY-8).  As long as the receiving TCP peer continues to
  send acknowledgments in response to the probe segments, the sending
  TCP peer MUST allow the connection to stay open (MUST-37).  This
  enables TCP to function in scenarios such as the "printer ran out of
  paper" situation described in Section 4.2.2.17 of [19].  The behavior
  is subject to the implementation's resource management concerns, as
  noted in [41].
-/

/-- The connection is deleted for a timeout (`CloseCause.timeout`) only for
one of the reasons the RFC gives.

* R2 (§3.8.3 (c)), in the response to the expiry of the timer with R2
  reached (`inResponse`), not while zero-window probes are answered
  (MUST-37). For a SYN: "R2 for a SYN segment
  MUST be set large enough to provide retransmission of the segment for at
  least 3 minutes (MUST-23)." The SYN age starts when TCP hands the
  segment to the lower layer. The observed wire time is used by user timeout.
* The user timeout (§3.9.1.1): "If data is not successfully delivered to
  the destination within the timeout period, the TCP endpoint will abort
  the connection"; §3.8.3: "The application can close the connection (i.e.,
  give up on the open attempt) sooner, of course."
* Keep-alives (§3.8.4): with nothing outstanding and keep-alives on; "if a
  keep-alive mechanism is implemented it MUST NOT interpret failure to
  respond to any specific probe as a dead connection (MUST-29)", so at least
  two probes went unanswered.

The user-timeout disjunct uses `stalledSince`, so partial-ACK progress resets
the user-timeout stall clock. -/
def TimeoutCloseOk (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i t c, (c = .timeout ∨ c = .toListenTimeout) → tr[i]? = some (.wire (.closed t c)) →
    let p := proj (tr.take i)
    (∃ j te y r2, inResponse tr j i = true ∧ tr[j]? = some (.timerExpired te) ∧
      let q := tr.take (j + 1)
      probesAnswered a (proj q) = false ∧ earliestRtoPosition a q = some y ∧
        (thresholds cfg a q y).2 = some r2 ∧ reached a q y te r2 = true ∧
        (awaitingSynAck a (proj q) = true → ∀ f,
          ordinaryRtoStallSince a q y = some f → f + 180000 ≤ t)) ∨
    (c = .timeout ∧ probesAnswered a p = false ∧
      ∃ ms y f, userTimeoutNow (tr.take i) = some ms ∧ earliestOutstanding a p = some y ∧
        stalledSince a (tr.take i) y = some f ∧ f + ms ≤ t) ∨
    (c = .timeout ∧ earliestOutstanding a p = none ∧ (keepAliveNow cfg (tr.take i)).1 = true ∧
      2 ≤ keepAlivesUnanswered a p ∧
      ∀ tk, lastKeepAliveTime a p = some tk →
        (tk : Rat) + (rtoAfter cfg.rto a (tr.take i)).rto ≤ (t : Rat))

/-- An expired orphan deadline deletes the row without reporting to the released name. -/
def orphanCloseEntries {M : Type} (t : Nat) : List (Entry M) :=
  [.orphanTimerExpired t, .wire (.closed t .orphanExpired)]

/-- The orphan FIN-WAIT-2 timer starts at application release or at entry
into FIN-WAIT-2, whichever is later. The delay uses the setting at release
and the retransmission interval at arming. -/
def OrphanDeadlineAt (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message))
    (k j n releaseTime : Nat) (entry : Entry Message) (deadline : Nat) : Prop :=
  j < k ∧ tr[j]? = some (.user releaseTime .release) ∧
  n < k ∧ tr[n]? = some entry ∧
  finWait2 a (proj (tr.take n)) = false ∧
  (∀ m, n < m → m ≤ k →
    finWait2 a (proj (tr.take m)) = true ∧ ended (proj (tr.take m)) = false) ∧
  let anchor := max releaseTime entry.time
  let beforeExpiry := tr.take k
  anchor + (settingsNow cfg (tr.take j)).finTimeoutMs ≤ deadline ∧
  (anchor : Rat) + (7 / 2 : Rat) * rtoAtReaction cfg.rto a beforeExpiry (max j n) ≤ (deadline : Rat)

def OrphanCloseAt (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message))
    (i t : Nat) : Prop :=
    ∃ k j n releaseTime entry,
      inResponse tr k i = true ∧ tr[k]? = some (.orphanTimerExpired t) ∧
      OrphanDeadlineAt cfg a tr k j n releaseTime entry t

private theorem OrphanDeadlineAt.append {cfg : EndpointConfig} {a : Agreed}
    {tr more : List (Entry Message)} {k j n releaseTime deadline : Nat} {entry : Entry Message}
    (armed : OrphanDeadlineAt cfg a tr k j n releaseTime entry deadline)
    (prefixBound : k ≤ tr.length) : OrphanDeadlineAt cfg a (tr ++ more) k j n releaseTime entry deadline := by
  obtain ⟨hj, released, hn, entered, beforeEntry, stays, setting, rto⟩ := armed
  have take : ∀ p ≤ k, (tr ++ more).take p = tr.take p :=
    fun _ bound => List.take_append_of_le_length (bound.trans prefixBound)
  refine ⟨hj, by rwa [List.getElem?_append_left (lt_of_lt_of_le hj prefixBound)],
    hn, by rwa [List.getElem?_append_left (lt_of_lt_of_le hn prefixBound)],
    by rwa [take n (Nat.le_of_lt hn)], fun m fromEntry untilExpiry => ?_, ?_, ?_⟩
  · rw [take m untilExpiry]
    exact stays m fromEntry untilExpiry
  · rwa [take j (Nat.le_of_lt hj)]
  · rwa [take k (Nat.le_refl _)]

/-- A live interval keeps its original deadline when later entries preserve its arming RTO. -/
theorem OrphanDeadlineAt.extend {cfg : EndpointConfig} {a : Agreed}
    {tr more : List (Entry Message)} {j n releaseTime deadline : Nat} {entry : Entry Message}
    (armed : OrphanDeadlineAt cfg a tr tr.length j n releaseTime entry deadline)
    (waiting : ∀ m, tr.length < m → m ≤ (tr ++ more).length →
      finWait2 a (proj ((tr ++ more).take m)) = true ∧ ended (proj ((tr ++ more).take m)) = false)
    (rto : rtoAtReaction cfg.rto a (tr ++ more) (max j n) ≤ rtoAtReaction cfg.rto a tr (max j n)) :
    OrphanDeadlineAt cfg a (tr ++ more) (tr ++ more).length j n releaseTime entry deadline := by
  obtain ⟨hj, released, hn, entered, before, stays, setting, floor⟩ :=
    armed.append (more := more) (Nat.le_refl _)
  have length : tr.length ≤ (tr ++ more).length := by simp
  refine ⟨hj.trans_le length, released, hn.trans_le length, entered, before, ?_, setting, ?_⟩
  · intro m fromEntry untilNow
    by_cases original : m ≤ tr.length
    · exact stays m fromEntry original
    · exact waiting m (Nat.lt_of_not_ge original) untilNow
  · rw [List.take_length]
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at floor
    linarith only [rto, floor]

/-- Once the programmed deadline is reached, record the expiry immediately before deletion. -/
theorem OrphanCloseAt.of_deadline {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)}
    {j n releaseTime deadline t : Nat} {entry : Entry Message}
    (armed : OrphanDeadlineAt cfg a tr tr.length j n releaseTime entry deadline)
    (elapsed : deadline ≤ t) : OrphanCloseAt cfg a (tr ++ orphanCloseEntries t) (tr.length + 1) t := by
  have extended := OrphanDeadlineAt.append (more := orphanCloseEntries t) armed (Nat.le_refl _)
  obtain ⟨hj, released, hn, entered, beforeEntry, stays, setting, rto⟩ := extended
  have marker : (tr ++ orphanCloseEntries t)[tr.length]? = some (.orphanTimerExpired t) := by
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp [orphanCloseEntries]
  exact ⟨tr.length, j, n, releaseTime, entry, inResponse_next _ _, marker,
    hj, released, hn, entered, beforeEntry, stays,
    setting.trans elapsed, rto.trans (Rat.natCast_le_natCast.mpr elapsed)⟩

def OrphanCloseOk (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i t, tr[i]? = some (.wire (.closed t .orphanExpired)) → OrphanCloseAt cfg a tr i t

/-- Changing the negotiated options preserves expiry if it preserves the reads used to arm it. -/
theorem OrphanCloseOk.of_same_reads {cfg : EndpointConfig} {a a' : Agreed}
    {tr : List (Entry Message)} (ok : OrphanCloseOk cfg a tr)
    (state : ∀ n, finWait2 a (proj (tr.take n)) = finWait2 a' (proj (tr.take n)))
    (rto : ∀ k j, rtoAtReaction cfg.rto a (tr.take k) j = rtoAtReaction cfg.rto a' (tr.take k) j) :
    OrphanCloseOk cfg a' tr := by
  intro i t closed
  obtain ⟨k, j, n, at_, entry, reacts, marker, hj, release, hn, entered, before, stays, setting, delay⟩ :=
    ok i t closed
  refine ⟨k, j, n, at_, entry, reacts, marker, hj, release, hn, entered, ?_, ?_, setting, ?_⟩
  · rwa [← state n]
  · intro m after beforeExpiry
    rw [← state m]
    exact stays m after beforeExpiry
  · rw [← rto]
    exact delay

/-- Later entries extend the trace without changing the history of any
orphan expiry already in it. -/
theorem OrphanCloseOk.append_of_new {cfg : EndpointConfig} {a : Agreed}
    {tr more : List (Entry Message)} (ok : OrphanCloseOk cfg a tr)
    (newExpiry : ∀ i t, tr.length ≤ i → (tr ++ more)[i]? = some (.wire (.closed t .orphanExpired)) →
      OrphanCloseAt cfg a (tr ++ more) i t) :
    OrphanCloseOk cfg a (tr ++ more) := by
  intro i t closed
  by_cases before : i < tr.length
  · rw [List.getElem?_append_left before] at closed
    obtain ⟨k, j, n, releaseTime, entry, reaction, expires, armed⟩ := ok i t closed
    have hk := Nat.lt_trans (lt_of_inResponse reaction) before
    exact ⟨k, j, n, releaseTime, entry,
      by rwa [inResponse_append _ _ _ _ (Nat.le_of_lt before)],
      by rwa [List.getElem?_append_left hk], armed.append (Nat.le_of_lt hk)⟩
  · exact newExpiry i t (by omega) closed

theorem OrphanCloseOk.append {cfg : EndpointConfig} {a : Agreed} {tr more : List (Entry Message)}
    (ok : OrphanCloseOk cfg a tr)
    (noExpiry : ∀ t, Entry.wire (.closed t .orphanExpired) ∉ more) :
    OrphanCloseOk cfg a (tr ++ more) := by
  apply ok.append_of_new
  intro i t after closed
  rw [List.getElem?_append_right after] at closed
  exact (noExpiry t (List.mem_of_getElem? closed)).elim

theorem OrphanCloseOk.append_expiry {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {t : Nat} (ok : OrphanCloseOk cfg a tr)
    (expired : OrphanCloseAt cfg a (tr ++ orphanCloseEntries t) (tr.length + 1) t) :
    OrphanCloseOk cfg a (tr ++ orphanCloseEntries t) := by
  apply ok.append_of_new
  intro i stamp after closed
  have bound := (List.getElem?_eq_some_iff.1 closed).1
  simp only [List.length_append, orphanCloseEntries, List.length_cons, List.length_nil] at bound
  rw [List.getElem?_append_right after] at closed
  rcases (show i - tr.length = 0 ∨ i - tr.length = 1 by omega) with first | last
  · simp [orphanCloseEntries, first] at closed
  · have atClose : i = tr.length + 1 := by omega
    obtain rfl : stamp = t := by simpa [orphanCloseEntries, last] using closed.symm
    exact atClose.symm ▸ expired

/-- The adjacent expiry marker fixes the prefix whose FIN-WAIT-2 state authorizes deletion. -/
theorem OrphanCloseAt.finWait2_before_expiry {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {t : Nat}
    (expired : OrphanCloseAt cfg a (tr ++ orphanCloseEntries t) (tr.length + 1) t) :
    finWait2 a (proj tr) = true := by
  obtain ⟨k, _, n, _, _, response, _, _, _, entered, _, _, stays, _⟩ := expired
  have before := lt_of_inResponse response
  have atExpiry : k = tr.length := by
    by_contra different
    have earlier : k < tr.length := by omega
    have marker : (tr ++ orphanCloseEntries t)[tr.length]? = some (.orphanTimerExpired t) := by
      rw [List.getElem?_append_right (Nat.le_refl _)]
      simp [orphanCloseEntries]
    unfold inResponse at response
    simp only [Bool.and_eq_true, List.all_eq_true] at response
    have seen := response.2 tr.length (List.mem_range.mpr (by omega))
    simp [marker, Entry.input, Nat.not_le_of_lt earlier] at seen
  subst k
  have settled := (stays tr.length entered (Nat.le_refl _)).1
  rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at settled
  exact settled

theorem OrphanCloseOk.snoc {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)}
    {e : Entry Message} (ok : OrphanCloseOk cfg a tr)
    (noExpiry : ∀ t, e ≠ .wire (.closed t .orphanExpired)) :
    OrphanCloseOk cfg a (tr ++ [e]) :=
  ok.append fun t mem => noExpiry t (List.mem_singleton.mp mem).symm

/-! ## RFC 9293 §3.8.4: keep-alives -/

/- RFC 9293 §3.8.4, verbatim:

  3.8.4.  TCP Keep-Alives

     A TCP connection is said to be "idle" if for some long amount of time
     there have been no incoming segments received and there is no new or
     unacknowledged data to be sent.

     Implementers MAY include "keep-alives" in their TCP implementations
     (MAY-5), although this practice is not universally accepted.  Some
     TCP implementations, however, have included a keep-alive mechanism.
     To confirm that an idle connection is still active, these
     implementations send a probe segment designed to elicit a response
     from the TCP peer.  Such a segment generally contains SEG.SEQ =
     SND.NXT-1 and may or may not contain one garbage octet of data.  If
     keep-alives are included, the application MUST be able to turn them
     on or off for each TCP connection (MUST-24), and they MUST default to
     off (MUST-25).

     Keep-alive packets MUST only be sent when no sent data is
     outstanding, and no data or acknowledgment packets have been received
     for the connection within an interval (MUST-26).  This interval MUST
     be configurable (MUST-27) and MUST default to no less than two hours
     (MUST-28).

     It is extremely important to remember that ACK segments that contain
     no data are not reliably transmitted by TCP.  Consequently, if a
     keep-alive mechanism is implemented it MUST NOT interpret failure to
     respond to any specific probe as a dead connection (MUST-29).

     An implementation SHOULD send a keep-alive segment with no data
     (SHLD-12); however, it MAY be configurable to send a keep-alive
     segment containing one garbage octet (MAY-6), for compatibility with
     erroneous TCP implementations.
-/

/-- RFC 9293 §3.8.4: "If keep-alives are included, the application MUST be
able to turn them on or off for each TCP connection (MUST-24), and they
MUST default to off (MUST-25). Keep-alive packets MUST only be sent when no
sent data is outstanding, and no data or acknowledgment packets have been
received for the connection within an interval (MUST-26). This interval
MUST be configurable (MUST-27) and MUST default to no less than two hours
(MUST-28)." A keep-alive (`keepAliveForm`, which also requires SND.UNA =
SND.NXT) is sent only with keep-alives on, and no segment arrived within the
interval in force. -/
def KeepAliveOk (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x _ =>
      let p := proj pe.1
      keepAliveForm (sndState a p) x.seg = true →
        (keepAliveNow cfg pe.1).1 = true ∧
        (∀ r, ((rxs p).filter (fun r => r.d.action == .process)).getLast? = some r →
          r.t + (keepAliveNow cfg pe.1).2 ≤ x.t) ∧
        (∀ tk, lastKeepAliveTime a p = some tk →
          (tk : Rat) + (rtoAfter cfg.rto a pe.1).rto ≤ (x.t : Rat))
    | _ => True

/-! ## RFC 5681: congestion control -/

/- RFC 5681 §3.1, verbatim:

  IW, the initial value of cwnd, MUST be set using the following
  guidelines as an upper bound.

  If SMSS > 2190 bytes:
      IW = 2 * SMSS bytes and MUST NOT be more than 2 segments
  If (SMSS > 1095 bytes) and (SMSS <= 2190 bytes):
      IW = 3 * SMSS bytes and MUST NOT be more than 3 segments
  if SMSS <= 1095 bytes:
      IW = 4 * SMSS bytes and MUST NOT be more than 4 segments
-/

/-- RFC 5681 §3.1: "IW, the initial value of cwnd, MUST be set using the
following guidelines as an upper bound." "If SMSS > 2190 bytes: IW = 2 * SMSS
bytes and MUST NOT be more than 2 segments"; "If (SMSS > 1095 bytes) and
(SMSS <= 2190 bytes): IW = 3 * SMSS bytes and MUST NOT be more than 3
segments"; "if SMSS <= 1095 bytes: IW = 4 * SMSS bytes and MUST NOT be more
than 4 segments". -/
def initialWindowSegments (mss : Nat) : Nat :=
  if mss > 2190 then 2 else if mss > 1095 then 3 else 4

def initialWindow (mss : Nat) : Nat :=
  initialWindowSegments mss * mss

/- RFC 5681 §3.1, verbatim:

  When a TCP sender detects segment loss using the retransmission timer
  and the given segment has not yet been resent by way of the
  retransmission timer, the value of ssthresh MUST be set to no more
  than the value given in equation (4):

     ssthresh = max (FlightSize / 2, 2*SMSS)            (4)

  where, as discussed above, FlightSize is the amount of outstanding
  data in the network.
-/

/-- RFC 5681 §3.1, equation (4): "ssthresh = max (FlightSize / 2, 2*SMSS)". -/
def lossThreshold (flight mss : Nat) : Nat := max (flight / 2) (2 * mss)

/-- Slow-start threshold on loss or timeout: RFC 5681 §3.1 equation (4)
(`0.5 * FlightSize`) for NewReno, or RFC 9438 §4.6 (`0.7 * FlightSize`) when
CUBIC is enabled. -/
def lossThresholdFor (cubic : Bool) (flight mss : Nat) : Nat :=
  if cubic then max (7 * flight / 10) (2 * mss) else lossThreshold flight mss

/- RFC 5681 §2, verbatim:

  FLIGHT SIZE: The amount of data that has been sent but not yet
     cumulatively acknowledged.
-/

/-- FLIGHT SIZE (RFC 5681 §2): "The amount of data that has been sent but not
yet cumulatively acknowledged." -/
def flightSize (a : Agreed) (p : List Event) : Nat :=
  let st := sndState a p
  if st.iss.isSome then (st.nxt - st.una).toNat else 0

/- RFC 5681 §3.1, verbatim:

  As specified in [RFC3390], the SYN/ACK and the acknowledgment of the
  SYN/ACK MUST NOT increase the size of the congestion window.
  Further, if the SYN or SYN/ACK is lost, the initial window used by a
  sender after a correctly transmitted SYN MUST be one segment
  consisting of at most SMSS bytes.
-/

/-- The SYN or SYN/ACK was lost (RFC 5681 §3.1): this side sent its initial
SYN or SYN/ACK more than once, or a processed peer initial SYN or SYN/ACK
arrived more than once (distinguishing simultaneous open's distinct SYN and
SYN/ACK and ignoring unaccepted/spoofed SYNs). -/
def synLost (p : List Event) : Bool :=
  decide (1 < ((ourSyns p).filter (·.isInitialSyn)).length) ||
  decide (1 < ((ourSyns p).filter (·.isSynAck)).length) ||
  decide (1 < ((rxs p).filter fun r => r.d.action == .process && r.seg.isInitialSyn).length) ||
  decide (1 < ((rxs p).filter fun r => r.d.action == .process && r.seg.isSynAck).length)

/- RFC 5681 §3.2, verbatim:

  2.  When the third duplicate ACK is received, a TCP MUST set ssthresh
      to no more than the value given in equation (4).  When [RFC3042]
      is in use, additional data sent in limited transmit MUST NOT be
      included in this calculation.
-/

/-- A log position whose entry is a duplicate ACK (`isDuplicateAck`). -/
def dupAckEntry (a : Agreed) (q : List (Entry Message) × Entry Message) : Bool :=
  match q.2 with
  | .received x _ => isDuplicateAck a (proj q.1) x
  | _ => false

/-- The last duplicate ACK received carried SACK information not reported
before (RFC 5681 §3.2 step 1; RFC 6675 §2: under SACK a duplicate ACK
without new SACK information does not count): a block not within one of the
valid blocks held since the last retransmission timeout and not yet covered
by the cumulative ACK (`sackedBlocksSinceRto` before it; RFC 2018 §5.1 and
RFC 6675 §5.1: after a timeout the sender ignores prior SACK information).
Arrivals that are not duplicate ACKs leave the verdict as it was. -/
def newSackInfo (a : Agreed) (tr : List (Entry Message)) : Bool :=
  match ((prefixes tr).filter (dupAckEntry a)).getLast? with
  | some (q, .received r _) =>
    let held := sackedBlocksSinceRto a q
    r.seg.sackValues.flatten.any fun b =>
      !held.any fun e => SackBlock.within b e
  | _ => false

/-- The duplicate ACKs authorize a Limited Transmit send only before
recovery, and only with new information on a connection using SACK
(agreed, RFC 2018; RFC 3042 §2). -/
def limitedTransmitAllowed (a : Agreed) (tr : List (Entry Message)) : Bool :=
  let p := proj tr
  decide (1 ≤ dupAcks a tr ∧ dupAcks a tr ≤ 2) && !inRecovery a tr &&
    (!sackAgreed p || newSackInfo a tr)

/-- A Limited Transmit send (RFC 3042 §2): new data at SND.NXT while the
duplicate ACKs allow it and the flight has reached cwnd. -/
def limitedTransmitSend (a : Agreed) (tr : List (Entry Message)) (s : Segment) : Bool :=
  let p := proj tr
  limitedTransmitAllowed a tr &&
    (congestionNow tr).any (fun c => decide (c.cwnd ≤ flightSize a p)) &&
    (s.header.seq == (sndState a p).nxt)

/-- Limited Transmit octets excluded from the loss threshold. A new send
at SND.NXT uses the duplicate ACK allowance once the flight reaches cwnd.
Advancing ACKs and retransmission timeouts reset the count. -/
def limitedSent (a : Agreed) (tr : List (Entry Message)) : Nat :=
  (prefixes tr).foldl (fun count (pre, event) =>
    let p := proj pre
    match event with
    | .received x _ => if acksNew a p x then 0 else count
    | .sent x _ =>
      if limitedTransmitAllowed a pre &&
          (congestionNow pre).any (fun c => decide (c.cwnd ≤ flightSize a p)) &&
          (x.seg.header.seq == (sndState a p).nxt) then
        count + newOctets a p x.seg
      else count
    | .timerExpired _ => 0
    | _ => count) 0

theorem limitedSent_snoc_received_old (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) (h : acksNew a (proj tr) x = false) :
    limitedSent a (tr ++ [.received x m]) = limitedSent a tr := by
  unfold limitedSent
  rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [h, Bool.false_eq_true, ↓reduceIte]

theorem limitedSent_snoc_report (a : Agreed) (tr : List (Entry Message))
    (t : Nat) (r : Report) : limitedSent a (tr ++ [.report t r]) = limitedSent a tr := by
  unfold limitedSent
  rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]

/- RFC 5681 §3.1, verbatim:

  When a TCP sender detects segment loss using the retransmission timer
  and the given segment has not yet been resent by way of the
  retransmission timer, the value of ssthresh MUST be set to no more
  than the value given in equation (4):

     ssthresh = max (FlightSize / 2, 2*SMSS)            (4)

  where, as discussed above, FlightSize is the amount of outstanding
  data in the network.

  On the other hand, when a TCP sender detects segment loss using the
  retransmission timer and the given segment has already been
  retransmitted by way of the retransmission timer at least once, the
  value of ssthresh is held constant.
-/

/-- Log index of the first transmission of position `y` since it last became
outstanding, if any. -/
def firstTransmissionIdx (a : Agreed) (tr : List (Entry Message)) (y : UInt32) : Option Nat :=
  (prefixes tr).foldl (fun acc pe =>
    let q := proj pe.1
    match pe.2 with
    | .sent x _ =>
      if streamSend a q x.seg && occupies x.seg y then acc.or (some pe.1.length) else acc
    | _ => if outstanding (sndState a (proj (pe.1 ++ [pe.2]))) y then acc else none) none

/-- Whether an earlier timer prompted a retransmission of this position in
its current outstanding run. The fold also tracks whether a retransmission
timeout is active at this point in the log. -/
def timerResentPosition (a : Agreed) (tr : List (Entry Message)) (y : UInt32) :
    Bool × Bool :=
  (prefixes tr).foldl (fun state (pre, e) =>
    let active := state.1
    let resent := state.2
    let p := proj pre
    let zeroWindow := zeroWindowRegime a p
    match e with
    | .timerExpired _ =>
      ((earliestOutstanding a p).isSome && !zeroWindow, resent)
    | .sent x _ =>
      (active, resent ||
        (active && retransmits a p x.seg y && (!zeroWindow || x.seg.header.flags.syn)))
    | .received x _ =>
      (active && !acksNew a p x,
        resent && outstanding (sndState a (p ++ [.received x])) y)
    | .lossDetected _ _ => (false, resent)
    | _ => (active, resent)) (false, false)

/-- RFC 5681 §3.1 holds the threshold for a position after a timer
retransmission of that position has appeared in the send log. -/
def resentByTimer (a : Agreed) (tr : List (Entry Message)) : Bool :=
  match earliestOutstanding a (proj tr) with
  | none => false
  | some y => (timerResentPosition a tr y).2

/- RFC 5681 §3, verbatim:

  developed in [Jac88] and [Jac90].  In some situations, it may be
  beneficial for a TCP sender to be more conservative than the
  algorithms allow; however, a TCP MUST NOT be more aggressive than the
  following algorithms allow (that is, MUST NOT send data when the
  value of cwnd computed by the following algorithms would not allow
  the data to be sent).
-/

/- RFC 5681 §3.1, verbatim:

  3.1.  Slow Start and Congestion Avoidance

     The slow start and congestion avoidance algorithms MUST be used by a
     TCP sender to control the amount of outstanding data being injected
     into the network.  To implement these algorithms, two variables are
     added to the TCP per-connection state.  The congestion window (cwnd)
     is a sender-side limit on the amount of data the sender can transmit
     into the network before receiving an acknowledgment (ACK), while the
     receiver's advertised window (rwnd) is a receiver-side limit on the
     amount of outstanding data.  The minimum of cwnd and rwnd governs
     data transmission.

     Another state variable, the slow start threshold (ssthresh), is used
     to determine whether the slow start or congestion avoidance algorithm
     is used to control data transmission, as discussed below.

     Beginning transmission into a network with unknown conditions
     requires TCP to slowly probe the network to determine the available
     capacity, in order to avoid congesting the network with an
     inappropriately large burst of data.  The slow start algorithm is
     used for this purpose at the beginning of a transfer, or after
     repairing loss detected by the retransmission timer.  Slow start
     additionally serves to start the "ACK clock" used by the TCP sender
     to release data into the network in the slow start, congestion
     avoidance, and loss recovery algorithms.

     IW, the initial value of cwnd, MUST be set using the following
     guidelines as an upper bound.

     If SMSS > 2190 bytes:
         IW = 2 * SMSS bytes and MUST NOT be more than 2 segments
     If (SMSS > 1095 bytes) and (SMSS <= 2190 bytes):
         IW = 3 * SMSS bytes and MUST NOT be more than 3 segments
     if SMSS <= 1095 bytes:
         IW = 4 * SMSS bytes and MUST NOT be more than 4 segments

     As specified in [RFC3390], the SYN/ACK and the acknowledgment of the
     SYN/ACK MUST NOT increase the size of the congestion window.
     Further, if the SYN or SYN/ACK is lost, the initial window used by a
     sender after a correctly transmitted SYN MUST be one segment
     consisting of at most SMSS bytes.

     A detailed rationale and discussion of the IW setting is provided in
     [RFC3390].

     When initial congestion windows of more than one segment are
     implemented along with Path MTU Discovery [RFC1191], and the MSS
     being used is found to be too large, the congestion window cwnd
     SHOULD be reduced to prevent large bursts of smaller segments.
     Specifically, cwnd SHOULD be reduced by the ratio of the old segment
     size to the new segment size.

     The initial value of ssthresh SHOULD be set arbitrarily high (e.g.,
     to the size of the largest possible advertised window), but ssthresh
     MUST be reduced in response to congestion.  Setting ssthresh as high
     as possible allows the network conditions, rather than some arbitrary
     host limit, to dictate the sending rate.  In cases where the end
     systems have a solid understanding of the network path, more
     carefully setting the initial ssthresh value may have merit (e.g.,
     such that the end host does not create congestion along the path).

     The slow start algorithm is used when cwnd < ssthresh, while the
     congestion avoidance algorithm is used when cwnd > ssthresh.  When
     cwnd and ssthresh are equal, the sender may use either slow start or
     congestion avoidance.

     During slow start, a TCP increments cwnd by at most SMSS bytes for
     each ACK received that cumulatively acknowledges new data.  Slow
     start ends when cwnd exceeds ssthresh (or, optionally, when it
     reaches it, as noted above) or when congestion is observed.  While
     traditionally TCP implementations have increased cwnd by precisely
     SMSS bytes upon receipt of an ACK covering new data, we RECOMMEND
     that TCP implementations increase cwnd, per:

        cwnd += min (N, SMSS)                      (2)

     where N is the number of previously unacknowledged bytes acknowledged
     in the incoming ACK.  This adjustment is part of Appropriate Byte
     Counting [RFC3465] and provides robustness against misbehaving
     receivers that may attempt to induce a sender to artificially inflate
     cwnd using a mechanism known as "ACK Division" [SCWA99].  ACK
     Division consists of a receiver sending multiple ACKs for a single
     TCP data segment, each acknowledging only a portion of its data.  A
     TCP that increments cwnd by SMSS for each such ACK will
     inappropriately inflate the amount of data injected into the network.

     During congestion avoidance, cwnd is incremented by roughly 1 full-
     sized segment per round-trip time (RTT).  Congestion avoidance
     continues until congestion is detected.  The basic guidelines for
     incrementing cwnd during congestion avoidance are:

        * MAY increment cwnd by SMSS bytes

        * SHOULD increment cwnd per equation (2) once per RTT

        * MUST NOT increment cwnd by more than SMSS bytes

     We note that [RFC3465] allows for cwnd increases of more than SMSS
     bytes for incoming acknowledgments during slow start on an
     experimental basis; however, such behavior is not allowed as part of
     the standard.

     The RECOMMENDED way to increase cwnd during congestion avoidance is
     to count the number of bytes that have been acknowledged by ACKs for
     new data.  (A drawback of this implementation is that it requires
     maintaining an additional state variable.)  When the number of bytes
     acknowledged reaches cwnd, then cwnd can be incremented by up to SMSS
     bytes.  Note that during congestion avoidance, cwnd MUST NOT be

     increased by more than SMSS bytes per RTT.  This method both allows
     TCPs to increase cwnd by one segment per RTT in the face of delayed
     ACKs and provides robustness against ACK Division attacks.

     Another common formula that a TCP MAY use to update cwnd during
     congestion avoidance is given in equation (3):

        cwnd += SMSS*SMSS/cwnd                     (3)

     This adjustment is executed on every incoming ACK that acknowledges
     new data.  Equation (3) provides an acceptable approximation to the
     underlying principle of increasing cwnd by 1 full-sized segment per
     RTT.  (Note that for a connection in which the receiver is
     acknowledging every-other packet, (3) is less aggressive than allowed
     -- roughly increasing cwnd every second RTT.)

     Implementation Note: Since integer arithmetic is usually used in TCP
     implementations, the formula given in equation (3) can fail to
     increase cwnd when the congestion window is larger than SMSS*SMSS.
     If the above formula yields 0, the result SHOULD be rounded up to 1
     byte.

     Implementation Note: Older implementations have an additional
     additive constant on the right-hand side of equation (3).  This is
     incorrect and can actually lead to diminished performance [RFC2525].

     Implementation Note: Some implementations maintain cwnd in units of
     bytes, while others in units of full-sized segments.  The latter will
     find equation (3) difficult to use, and may prefer to use the
     counting approach discussed in the previous paragraph.

     When a TCP sender detects segment loss using the retransmission timer
     and the given segment has not yet been resent by way of the
     retransmission timer, the value of ssthresh MUST be set to no more
     than the value given in equation (4):

        ssthresh = max (FlightSize / 2, 2*SMSS)            (4)

     where, as discussed above, FlightSize is the amount of outstanding
     data in the network.

     On the other hand, when a TCP sender detects segment loss using the
     retransmission timer and the given segment has already been
     retransmitted by way of the retransmission timer at least once, the
     value of ssthresh is held constant.

     Implementation Note: An easy mistake to make is to simply use cwnd,
     rather than FlightSize, which in some implementations may
     incidentally increase well beyond rwnd.

     Furthermore, upon a timeout (as specified in [RFC2988]) cwnd MUST be
     set to no more than the loss window, LW, which equals 1 full-sized
     segment (regardless of the value of IW).  Therefore, after
     retransmitting the dropped segment the TCP sender uses the slow start
     algorithm to increase the window from 1 full-sized segment to the new
     value of ssthresh, at which point congestion avoidance again takes
     over.

     As shown in [FF96] and [RFC3782], slow-start-based loss recovery
     after a timeout can cause spurious retransmissions that trigger
     duplicate acknowledgments.  The reaction to the arrival of these
     duplicate ACKs in TCP implementations varies widely.  This document
     does not specify how to treat such acknowledgments, but does note
     this as an area that may benefit from additional attention,
     experimentation and specification.
-/

/- RFC 5681 §3.2, verbatim:

  The fast retransmit and fast recovery algorithms are implemented
  together as follows.

  1.  On the first and second duplicate ACKs received at a sender, a
      TCP SHOULD send a segment of previously unsent data per [RFC3042]
      provided that the receiver's advertised window allows, the total
      FlightSize would remain less than or equal to cwnd plus 2*SMSS,
      and that new data is available for transmission.  Further, the
      TCP sender MUST NOT change cwnd to reflect these two segments
      [RFC3042].  Note that a sender using SACK [RFC2018] MUST NOT send
      new data unless the incoming duplicate acknowledgment contains
      new SACK information.

  2.  When the third duplicate ACK is received, a TCP MUST set ssthresh
      to no more than the value given in equation (4).  When [RFC3042]
      is in use, additional data sent in limited transmit MUST NOT be
      included in this calculation.

  3.  The lost segment starting at SND.UNA MUST be retransmitted and
      cwnd set to ssthresh plus 3*SMSS.  This artificially "inflates"
      the congestion window by the number of segments (three) that have
      left the network and which the receiver has buffered.

  4.  For each additional duplicate ACK received (after the third),
      cwnd MUST be incremented by SMSS.  This artificially inflates the
      congestion window in order to reflect the additional segment that
      has left the network.

      Note: [SCWA99] discusses a receiver-based attack whereby many
      bogus duplicate ACKs are sent to the data sender in order to
      artificially inflate cwnd and cause a higher than appropriate

      sending rate to be used.  A TCP MAY therefore limit the number of
      times cwnd is artificially inflated during loss recovery to the
      number of outstanding segments (or, an approximation thereof).

      Note: When an advanced loss recovery mechanism (such as outlined
      in section 4.3) is not in use, this increase in FlightSize can
      cause equation (4) to slightly inflate cwnd and ssthresh, as some
      of the segments between SND.UNA and SND.NXT are assumed to have
      left the network but are still reflected in FlightSize.

  5.  When previously unsent data is available and the new value of
      cwnd and the receiver's advertised window allow, a TCP SHOULD
      send 1*SMSS bytes of previously unsent data.

  6.  When the next ACK arrives that acknowledges previously
      unacknowledged data, a TCP MUST set cwnd to ssthresh (the value
      set in step 2).  This is termed "deflating" the window.
-/

/- RFC 9438 §4.3, verbatim:

   When receiving a new ACK in congestion avoidance (where
   _cwnd_ could be greater than or less than _W_max_), CUBIC checks
   whether W_cubic(_t_) is less than _W_est_.  If so, CUBIC is in the
   Reno-friendly region and _cwnd_ SHOULD be set to _W_est_ at each
   reception of a new ACK.

   _W_est_ is set equal to _cwnd_epoch_ at the start of the congestion
   avoidance stage.  After that, on every new ACK, _W_est_ is updated
   using Figure 4.

                                          segments_acked
                   W    = W    + α      * ──────────────
                    est    est    cubic        cwnd
-/

/- RFC 9438 §4.2, verbatim:

   Upon receiving a new ACK during congestion avoidance, CUBIC computes
   the _target_ congestion window size after the next _RTT_ using
   Figure 1 as follows, where _RTT_ is the smoothed round-trip time.
   The lower and upper bounds below ensure that CUBIC's congestion
   window increase rate is non-decreasing and is less than the increase
   rate of slow start [SXEZ19].

                 ⎧
                 ⎪cwnd            if  W     (t + RTT) < cwnd
                 ⎪                     cubic
                 ⎨1.5 * cwnd      if  W     (t + RTT) > 1.5 * cwnd
        target = ⎪                     cubic
                 ⎪W     (t + RTT) otherwise
                 ⎩ cubic
-/

/- RFC 9438 §4.4, verbatim:

   When receiving a new ACK in congestion avoidance, if CUBIC is not in
   the Reno-friendly region and _cwnd_ is less than _W_max_, then CUBIC
   is in the concave region.  In this region, _cwnd_ MUST be incremented
   by

                               target - cwnd
                               ─────────────
                                    cwnd

   for each received new ACK, where _target_ is calculated as described
   in Section 4.2.
-/

/- RFC 9293 §3.8.6.1, verbatim:

   The sending TCP peer must regularly transmit at least one octet of
   new data (if available), or retransmit to the receiving TCP peer even
   if the send window is zero, in order to "probe" the window.  This
   retransmission is essential to guarantee that when either TCP peer
   has a zero window the reopening of the window will be reliably
   reported to the other.  This is referred to as Zero-Window Probing
   (ZWP) in other documents.
-/

/-- Upper bounds, read from the log, on RFC 9438's congestion-avoidance
`cwnd` and on its `W_est`, in octets: `(cwnd bound, W_est bound)`.

RFC 9438 §4.1.2: "_cwnd_: Current congestion window in segments", a real
number. On each new ACK in congestion avoidance under CUBIC (outside fast
recovery and loss episodes, cwnd above ssthresh) the RFC's cwnd either
grows by "(target - cwnd)/cwnd" (§§4.4, 4.5: "_cwnd_ MUST be incremented
by"), with "target" at most "1.5 * cwnd" (§4.2), so by at most half an SMSS;
or, in the Reno-friendly region, "_cwnd_ SHOULD be set to _W_est_" (§4.3).
`W_est` "is set equal to _cwnd_epoch_ at the start of the congestion
avoidance stage" and "on every new ACK" grows by "α_cubic *
segments_acked / cwnd" (§4.3, Figure 4; in octets `acked * SMSS / cwnd`),
with `α_cubic = 3 * (1 - β_cubic) / (1 + β_cubic)`. RFC 9438 §4.6
recommends β_cubic = 0.7, and RFC 5681 lets ssthresh be set below `β *
flight_size` ("no more than"), so the log does not fix β; for every β in
[0, 1) α_cubic is at most 3, the factor used here.

So, starting from the current cwnd (a stage starting now has `cwnd_epoch`
= cwnd and `W_est` = cwnd), each such ACK sets the `W_est` bound to
itself plus `⌈3 * acked * SMSS / cwnd⌉` and the cwnd bound to the larger of
itself plus `⌈SMSS / 2⌉` and the new `W_est` bound. Dividing by the
recorded cwnd, never above the RFC's own cwnd for a sender that is not more
aggressive than the RFC (RFC 5681 §3), only enlarges the growth. A stack
that keeps cwnd in whole segments and catches up later is never above
these bounds. A congestion avoidance stage ends at a congestion event
(§4.6: "CUBIC updates _W_max_ and reduces _cwnd_ and _ssthresh_"; §4.8 for
a timeout), so a record that lowers cwnd, and a retransmission timeout with
data outstanding, start both bounds again from zero. A restart after idle
(RFC 5681 §4.1, `.idleRestart`) is no congestion event and leaves both
bounds. Nor is a timer expiry in the zero-window regime
(`zeroWindowRegime`): it times a zero-window probe, which RFC 9293
§3.8.6.1 has the sender send "even if the send window is zero" in order
to probe the window, not a lost segment, so it leaves both bounds
too. -/
def cubicCaBounds (a : Agreed) (tr : List (Entry Message)) : Nat × Nat :=
  (prefixes tr).foldl (fun b pe => match pe.2 with
    | .received x _ =>
      let q := proj pe.1
      match congestionNow pe.1 with
      | some pc =>
        if cubicOn pe.1 && acksNew a q x && !inRecovery a pe.1 &&
            (lossEpisode a pe.1).1.isNone && decide (pc.ssthresh < pc.cwnd) then
          let acked := ((sndState a (q ++ [.received x])).una - (sndState a q).una).toNat
          let west := max b.2 pc.cwnd + (3 * acked * pc.smss + pc.cwnd - 1) / pc.cwnd
          (max (max b.1 pc.cwnd + (pc.smss + 1) / 2) west, west)
        else b
      | none => b
    | .congestion _ c =>
      match congestionNow pe.1 with
      | some pc => if c.cwnd < pc.cwnd then (0, 0) else b
      | none => (0, 0)
    | .timerExpired _ =>
      if (earliestOutstanding a (proj pe.1)).isSome && !zeroWindowRegime a (proj pe.1) then (0, 0)
      else b
    | _ => b) (0, 0)

/-- One congestion record `c` after the log `tr`, with `pc` the record
before. The record answers `lastCause tr`: the last entry before it that is
not one TCP makes beside its records (a segment sent, a report, an RTT
sample, the clearing of SRTT and RTTVAR, negative advice), with the log
before that entry. Only the first record after a cause answers it; a later
one answers the record before it, and so only lowers cwnd and ssthresh.

* The first record, at the end of the handshake, is IW (RFC 5681 §3.1): at
  most `initialWindow`; "the SYN/ACK and the acknowledgment of the SYN/ACK
  MUST NOT increase the size of the congestion window"; "if the SYN or
  SYN/ACK is lost, the initial window used by a sender after a correctly
  transmitted SYN MUST be one segment consisting of at most SMSS bytes".
* An ACK of new data: in fast recovery, "When the next ACK arrives that
  acknowledges previously unacknowledged data, a TCP MUST set cwnd to
  ssthresh (the value set in step 2)" (RFC 5681 §3.2 step 6); otherwise "During slow
  start, a TCP increments cwnd by at most SMSS bytes for each ACK received
  that cumulatively acknowledges new data" (RFC 5681 §3.1), and in congestion avoidance
  "MUST NOT increment cwnd by more than SMSS bytes" (RFC 5681 §3.1).
  With CUBIC on, slow start is as above ("When _cwnd_ is no more than
  _ssthresh_, CUBIC MUST employ a slow start algorithm", RFC 9438 §4.10).
  In congestion avoidance cwnd stays within RFC 9438's own growth, which
  has two cases. Outside the Reno-friendly region (the concave and convex
  regions, RFC 9438 §§4.4, 4.5), `_cwnd_` is incremented by
  `(target - cwnd)/cwnd` for each received new ACK, with target capped at
  RFC 9438 §4.2 "1.5 * cwnd", so each ACK raises cwnd by at most SMSS (RFC 5681
  §3.1: "MUST NOT increment cwnd by more than SMSS bytes"). In the
  Reno-friendly region, RFC 9438 §4.3: "CUBIC checks whether W_cubic(_t_)
  is less than _W_est_. If so, CUBIC is in the Reno-friendly region and
  _cwnd_ SHOULD be set to _W_est_ at each reception of a new ACK"; that
  step may exceed SMSS, so cwnd is then bounded by the log's `W_est`
  bound instead. Both cases are bounded from the log by
  `cubicCaBounds`. A cwnd kept in whole segments meets both.
* The first and second duplicate ACKs: "the TCP sender MUST NOT change cwnd
  to reflect these two segments" (RFC 5681 §3.2 step 1).
* The third: "When the third duplicate ACK is received, a TCP MUST set
  ssthresh to no more than the value given in equation (4). When [RFC3042]
  is in use, additional data sent in limited transmit MUST NOT be included
  in this calculation." (RFC 5681 §3.2 step 2) "cwnd set to ssthresh plus
  3*SMSS" (RFC 5681 §3.2 step 3).
* Later ones: "For each additional duplicate ACK received (after the
  third), cwnd MUST be incremented by SMSS" (RFC 5681 §3.2 step 4).
* A timer expiry: "When a TCP sender detects segment loss using the
  retransmission timer and the given segment has not yet been resent by way
  of the retransmission timer, the value of ssthresh MUST be set to no more
  than the value given in equation (4)" (RFC 5681 §3.1); "when ... the given segment has
  already been retransmitted by way of the retransmission timer at least
  once, the value of ssthresh is held constant" (RFC 5681 §3.1); "upon a
  timeout ... cwnd MUST be set to no more than the loss window, LW, which equals 1
  full-sized segment" (RFC 5681 §3.1).
* Anything else (an ECN-Echo, RFC 3168 §6.1.2) only lowers cwnd and
  ssthresh.

The restart after an idle period (§4.1) is not a congestion record: it is
an `.idleRestart` entry, checked by `IdleRestartStepOk`, and answers no
cause, so a cause before it still needs its own record.

§3: "a TCP MUST NOT be more aggressive than the following algorithms allow
(that is, MUST NOT send data when the value of cwnd computed by the
following algorithms would not allow the data to be sent)", so each value
is at most what the algorithm sets, and ssthresh never grows. -/
/- RFC 5681 §3.2, verbatim:

  6.  When the next ACK arrives that acknowledges previously
      unacknowledged data, a TCP MUST set cwnd to ssthresh (the value
      set in step 2).  This is termed "deflating" the window.
-/

def CongestionStepOk (a : Agreed) (tr : List (Entry Message)) (pc : Option CongestionVars)
    (c : CongestionVars) : Prop :=
  let p := proj tr
  match pc with
  | none =>
    established a p = true ∧ c.cwnd ≤ initialWindow c.smss ∧ (synLost p = true → c.cwnd ≤ c.smss)
  | some pc =>
    (c.ssthresh ≤ pc.ssthresh ∨
      (match lastTrigger tr with
       | some (j, e) =>
         !(tr.drop (j + 1)).any Entry.isCongestion = true ∧
         match e with
         | .received x _ =>
           entersFastRecovery a (tr.take j) x = true
         | .timerExpired _ => earliestOutstanding a (proj (tr.take j)) ≠ none
         | .lossDetected _ _ => True
         | _ => False
       | none => False)) ∧
    match lastTrigger tr with
    | some (j, e) =>
      if (tr.drop (j + 1)).any Entry.isCongestion then
        c.cwnd ≤ pc.cwnd ∧ c.ssthresh ≤ pc.ssthresh
      else
        let pre := tr.take j
        let q := proj pre
        match e with
        | .received x _ =>
          if acksNew a q x then
            (if (lossEpisode a pre).1.isSome then
               if repairs a pre x then c.cwnd ≤ c.ssthresh
               else
                 let acked := ((sndState a (q ++ [.received x])).una - (sndState a q).una).toNat
                 if sackAgreed q then c.cwnd ≤ pc.cwnd + c.smss
                 else c.cwnd ≤ pc.cwnd - acked + (if c.smss ≤ acked then c.smss else 0)
             else if inRecovery a pre then c.cwnd ≤ pc.ssthresh
             else if cubicOn pre then
               (if pc.cwnd ≤ pc.ssthresh then c.cwnd ≤ pc.cwnd + c.smss
                else (c.cwnd ≤ pc.cwnd + c.smss ∨ c.cwnd ≤ (cubicCaBounds a tr).2) ∧
                  c.cwnd ≤ (cubicCaBounds a tr).1)
             else c.cwnd ≤ pc.cwnd + c.smss)
          else if isDuplicateAck a q x then
            let dups := dupAcks a (tr.take (j + 1))
            if dups ≤ 2 ∧ inRecovery a pre = false ∧ (lossEpisode a pre).1 = none then
              c.cwnd ≤ pc.cwnd
            else if inRecovery a pre = true ∨ (lossEpisode a pre).1.isSome = true then
              c.cwnd ≤ pc.cwnd + c.smss ∧ c.ssthresh ≤ pc.ssthresh
            else if entersFastRecovery a pre x then
              c.ssthresh ≤ lossThresholdFor (cubicOn pre) (flightSize a q - limitedSent a pre) c.smss ∧
              c.cwnd ≤ c.ssthresh + 3 * c.smss
            else c.cwnd ≤ pc.cwnd ∧ c.ssthresh ≤ pc.ssthresh
          else c.cwnd ≤ pc.cwnd ∧ c.ssthresh ≤ pc.ssthresh
        | .timerExpired _ =>
          if earliestOutstanding a q = none then
            c.cwnd ≤ pc.cwnd ∧ c.ssthresh ≤ pc.ssthresh
          else
            c.cwnd ≤ c.smss ∧
            (if resentByTimer a pre then c.ssthresh = pc.ssthresh
             else c.ssthresh ≤ lossThresholdFor (cubicOn pre) (flightSize a q) c.smss)
        | .lossDetected t y =>
          if fastRetransmitLoss a pre t y then
            c.ssthresh ≤ lossThresholdFor (cubicOn pre) (flightSize a q - limitedSent a pre) c.smss ∧
            c.cwnd ≤ c.ssthresh + 3 * c.smss
          else
            c.ssthresh ≤ lossThresholdFor (cubicOn pre) (flightSize a q) c.smss ∧
            (c.cwnd ≤ pc.cwnd ∨ c.cwnd ≤ c.ssthresh + 3 * c.smss)
        | .icmp _ ic =>
          if ic.sourceQuench then c.cwnd = pc.cwnd ∧ c.ssthresh = pc.ssthresh
          else c.cwnd ≤ pc.cwnd ∧ c.ssthresh ≤ pc.ssthresh
        | _ => c.cwnd ≤ pc.cwnd ∧ c.ssthresh ≤ pc.ssthresh
    | none => c.cwnd ≤ pc.cwnd ∧ c.ssthresh ≤ pc.ssthresh

/- RFC 5681 §2, verbatim:

  SENDER MAXIMUM SEGMENT SIZE (SMSS): The SMSS is the size of the
     largest segment that the sender can transmit.  This value can be
     based on the maximum transmission unit of the network, the path
     MTU discovery [RFC1191, RFC4821] algorithm, RMSS (see next item),
     or other factors.  The size does not include the TCP/IP headers
     and options.
-/

/- RFC 5681 §4.3, verbatim:

  The non-SACK algorithms use "partial acknowledgments" (ACKs that
  cover previously unacknowledged data, but not all the data
  outstanding when loss was detected) to trigger retransmissions.
  [...]
  Finally, after all loss in the given window of segments has been
  successfully retransmitted, cwnd MUST be set to no more than ssthresh
  and congestion avoidance MUST be used to further increase cwnd.
-/

/- RFC 3168 §6.1.2, verbatim:

   the TCP source should not decrease the slow-start threshold, ssthresh,
   if it has been decreased within the last round trip time.
-/

/-- A larger path MTU was confirmed (RFC 4821, RFC 1191 §6.3; `.pathMtuConfirmed`)
since the last congestion record. -/
def pathConfirmedSinceRecord (tr : List (Entry Message)) : Bool :=
  (tr.reverse.takeWhile (!·.isCongestion)).any fun e => match e with
    | .wire (.pathMtuConfirmed _ _) => true
    | _ => false

/- RFC 7323 §3.2, verbatim:

   Once TSopt has been successfully negotiated, that is both <SYN> and
   <SYN,ACK> contain TSopt, the TSopt MUST be sent in every non-<RST>
   segment for the duration of the connection, and SHOULD be sent in an
   <RST> segment (see Section 5.2 for details).
-/

/- RFC 1191 §6.4, verbatim:

   TCP implementations that follow the "slow-start" congestion-avoidance
   algorithm [4] typically calculate and cache several other values
   derived from the PMTU.  It may be simpler to receive asynchronous
   notification when the PMTU changes, so that these variables may be
   updated.
-/

/- RFC 791 §3.1, verbatim:

        The option begins with the option type code.  The second octet
        is the option length which includes the option type code and the
        length octet, the pointer octet, and length-3 octets of route
        data.
        [...]
        A route data is composed of a series of internet addresses.
        Each internet address is 32 bits or 4 octets.
  [...]
    The internet header padding is used to ensure that the internet
    header ends on a 32 bit boundary.  The padding is zero.
-/

/-- IPoptionsize of a segment sent with the source route `r` (RFC 9293
§3.7.1: "IPoptionsize is the size of any IPv4 options or IPv6 extension
headers associated with a TCP connection"). The only IP option this
endpoint interface hands IP is the source route of §3.9.2.1 (MUST-51 to
MUST-53), the IPv4 IP Source Route Option: 3 octets and 4 per address
(RFC 791 §3.1), padded to a 32-bit boundary. §3.9.2.1 names no IPv6 form,
so on IPv6 the route adds none here. Any options IP inserts for its own
purposes are inside MMS_S (RFC 1122 §3.3.3: "<IP header size> in this
equation will be 20, unless the IP reserves space to insert IP options for
its own purposes"). -/
def sourceRouteOptionSize (v : IpVersion) : Option (List Nat) → Nat
  | some r => match v with
    | .v4 => (3 + 4 * r.length + 3) / 4 * 4
    | .v6 => 0
  | none => 0

/-- The IP options every segment of the connection carries at least: the
source route the application gave (MUST-51, MUST-52), or, on a passively
opened connection, the smallest of the return routes it may have saved
(MUST-53, `IpFieldsOk`); none otherwise. -/
def routeOptionFloor (net : Network) (tr : List (Entry Message)) : Nat :=
  match userRoute tr with
  | some r => sourceRouteOptionSize net.version (some r)
  | none =>
    if (lastCall tr fun c => match c with
        | .openPassive _ => some true
        | .openActive .. => some false
        | _ => none) == some true then
      (((returnRoutes tr).map fun r => sourceRouteOptionSize net.version (some r)).min?).getD 0
    else 0

/-- The largest segment the sender can transmit after `tr`, in data octets
(RFC 5681 §2: "The SMSS is the size of the largest segment that the sender
can transmit. This value can be based on the maximum transmission unit of
the network, the path MTU discovery [RFC1191, RFC4821] algorithm, RMSS (see
next item), or other factors. The size does not include the TCP/IP headers
and options."): Eff.snd.MSS (RFC 9293 §3.7.1, MUST-16) with SendMSS in
force, MMS_S from the IP layer and its path-MTU state (`pathLimit`; under
PAWS every segment is sent with DF within it, RFC 7323 §5.7), the TCP
header every segment carries (20 octets, 32 with the Timestamps option once
it is agreed, RFC 7323 §3.2: "the TSopt MUST be sent in every non-<RST>
segment"; the Data Offset counts 32-bit words, RFC 9293 §3.1), and the IP
options every segment carries (`routeOptionFloor`). -/
def smssCap (lcfg : LocalConfig) (net : Network) (a : Agreed) (tr : List (Entry Message)) : Nat :=
  effSndMss (sendMssNow net.version a (proj tr)) (pathLimit (lcfg.pathVersion net.version) (proj tr))
    (fixedHeaderLen + (if tsOkNow a (proj tr) then 12 else 0)) (routeOptionFloor net tr)

/-- RFC 5681 §4.1: "a TCP SHOULD set cwnd to no more than RW before
beginning transmission if the TCP has not sent data in an interval
exceeding the retransmission timeout"; "For the purposes of this standard,
we define RW = min(IW,cwnd)." An `.idleRestart t c` record after the log
`tr`: the last segment with data was sent more than the RTO before `t`
(`IdleRestartOk`'s own test), `c.cwnd` is at most RW, and ssthresh and SMSS
are kept. -/
def IdleRestartStepOk (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) (t : Nat)
    (c : CongestionVars) : Prop :=
  ∃ pc, congestionNow tr = some pc ∧
    c.cwnd ≤ min (initialWindow pc.smss) pc.cwnd ∧ c.ssthresh = pc.ssthresh ∧ c.smss = pc.smss ∧
    ∀ t0, ((txs (proj tr)).filter (fun x => !x.seg.data.isEmpty)).getLast?.map (·.t) = some t0 →
      (t0 : Rat) + (rtoAfter p a tr).rto < t

/-- The only outstanding sequence position is the octet first transmitted
as a probe into a closed peer window. An advancing ACK clears that origin,
even when the same wire sequence number is used again after wraparound. -/
def onlyZeroWindowProbeOutstanding (a : Agreed) (p : List Event) : Bool :=
  let zero q := adoptedZero a q
  (zero p && flightSize a p == 1) &&
    (withPrefix p).foldl (fun probe pe =>
      let before := sndState a pe.1
      match pe.2 with
      | .sent x =>
        probe || (zero pe.1 && before.synAcked && before.nxt == before.una &&
          x.seg.firstDataSeq == before.una && x.seg.data.length == 1 && x.seg.segLen == 1)
      | .received _ => probe && (sndStep a before pe).una == before.una
      | .closed .. => false
      | _ => probe) false

/-- Every congestion record follows the rules, SMSS is no more than the
largest segment the sender can transmit (`smssCap`: SendMSS and the current
path limit, less the headers and options every segment carries, RFC 5681
§2) and does not rise again unless a larger path MTU was confirmed
since the last record (SMSS is "the size of the largest segment that the
sender can transmit", RFC 5681 §2: the rules that use it as a count of
segments, the initial window's segment count of §3.1 and the `IsLost` octet
count of RFC 6675 §4, must not read a size the sender lowered for the moment
and then raised again), and mandatory congestion reductions on loss timeout (RFC 5681
§3.1, only when data is outstanding — not an idle ECN timer expiry per RFC
3168 §6.1.2 — including `ssthresh` via equation (4) on the first timeout for
a segment) and recovery exit outside a multi-loss `lossEpisode` (RFC 5681
§3.2 step 6, §4.3) are recorded before any subsequent data segment is sent.
So is a new SMSS after a path-MTU reduction that leaves the sender unable to
transmit a segment of the recorded SMSS. RFC 1191 §6.4 describes
updating values derived from the PMTU when the path MTU changes. RFC 5681
§2 defines SMSS. -/
def CongestionRecordsOk (lcfg : LocalConfig) (p : RtoProfile) (net : Network) (a : Agreed)
    (tr : List (Entry Message)) : Prop :=
  (∀ pe ∈ prefixes tr, match pe.2 with
    | .congestion _ c => CongestionStepOk a pe.1 (congestionNow pe.1) c ∧
        c.smss ≤ smssCap lcfg net a pe.1 ∧
        (∀ pc, congestionNow pe.1 = some pc → c.smss ≤ pc.smss ∨ pathConfirmedSinceRecord pe.1 = true)
    | .idleRestart t c => IdleRestartStepOk p a pe.1 t c
    | _ => True) ∧
  (∀ i t, tr[i]? = some (.timerExpired t) →
    established a (proj (tr.take i)) = true → (congestionNow (tr.take i)).isSome = true →
    earliestOutstanding a (proj (tr.take i)) ≠ none →
    onlyZeroWindowProbeOutstanding a (proj (tr.take i)) = false →
    ∀ j x m, i < j → tr[j]? = some (.sent x m) →
      streamSend a (proj (tr.take j)) x.seg = true → x.seg.data ≠ [] →
      ∃ k t' c, i < k ∧ k < j ∧ tr[k]? = some (.congestion t' c) ∧ c.cwnd ≤ c.smss ∧
        (resentByTimer a (tr.take i) = false →
          c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a (proj (tr.take i))) c.smss)) ∧
  (∀ i x m, tr[i]? = some (.received x m) →
    acksNew a (proj (tr.take i)) x = true → inRecovery a (tr.take i) = true →
    (lossEpisode a (tr.take i)).1.isNone = true →
    ∀ pc, congestionNow (tr.take i) = some pc →
    ∀ j s n, i < j → tr[j]? = some (.sent s n) →
      streamSend a (proj (tr.take j)) s.seg = true → s.seg.data ≠ [] →
      ∃ k t' c, i < k ∧ k < j ∧ tr[k]? = some (.congestion t' c) ∧ c.cwnd ≤ pc.ssthresh) ∧
  (∀ i t n, tr[i]? = some (.wire (.pathMtuReduced t n)) →
    ∀ pc, congestionNow (tr.take i) = some pc → smssCap lcfg net a (tr.take (i + 1)) < pc.smss →
    ∀ j s m, i < j → tr[j]? = some (.sent s m) →
      streamSend a (proj (tr.take j)) s.seg = true → s.seg.data ≠ [] →
      ∃ k t' c, i < k ∧ k < j ∧ tr[k]? = some (.congestion t' c))

private theorem old_entry_of_snoc {tr : List (Entry Message)} {e wanted : Entry Message}
    {i : Nat} (found : (tr ++ [e])[i]? = some wanted) (different : e ≠ wanted) :
    i < tr.length ∧ tr[i]? = some wanted := by
  by_cases earlier : i < tr.length
  · rw [List.getElem?_append_left earlier] at found
    exact ⟨earlier, found⟩
  · have bound := (List.getElem?_eq_some_iff.mp found).1
    have index : i = tr.length := by
      simp only [List.length_append, List.length_singleton] at bound
      omega
    subst i
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at found
    exact (different (Option.some.inj found)).elim

/-- A new congestion record must respect the current path limit and the
recorded SMSS until the log confirms a larger path. -/
def CongestionRecordOk (lcfg : LocalConfig) (net : Network) (a : Agreed)
    (tr : List (Entry Message)) (c : CongestionVars) : Prop :=
  CongestionStepOk a tr (congestionNow tr) c ∧ c.smss ≤ smssCap lcfg net a tr ∧
    (∀ pc, congestionNow tr = some pc → c.smss ≤ pc.smss ∨ pathConfirmedSinceRecord tr = true)

/-- A non-send entry preserves the existing congestion obligations. A new
congestion record must additionally satisfy the conditions at the old prefix,
and so must a restart after idle. -/
theorem CongestionRecordsOk.snoc_nonSend
    {lcfg : LocalConfig} {p : RtoProfile} {net : Network} {a : Agreed} {tr : List (Entry Message)}
    {e : Entry Message}
    (h : CongestionRecordsOk lcfg p net a tr)
    (notSent : ∀ x m, e ≠ .sent x m)
    (record : ∀ t c, e = .congestion t c → CongestionRecordOk lcfg net a tr c)
    (restart : ∀ t c, e = .idleRestart t c → IdleRestartStepOk p a tr t c := by
      intro _ _ h; cases h) :
    CongestionRecordsOk lcfg p net a (tr ++ [e]) := by
  have atOld {i : Nat} (hi : i < tr.length) :
      (tr ++ [e])[i]? = tr[i]? := List.getElem?_append_left hi
  have prefixOld {i : Nat} (hi : i ≤ tr.length) :
      (tr ++ [e]).take i = tr.take i := List.take_append_of_le_length hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro pe member
    rw [prefixes_append_singleton, List.mem_append] at member
    rcases member with old | new
    · exact h.1 pe old
    · simp only [List.mem_singleton] at new
      subst pe
      cases e <;> dsimp only
      · exact record _ _ rfl
      · exact restart _ _ rfl
  · intro i t ti est cong out probe j x m ij sent stream payload
    obtain ⟨hj, sentOld⟩ := old_entry_of_snoc sent (notSent x m)
    have hi : i < tr.length := Nat.lt_trans ij hj
    rw [atOld hi] at ti
    rw [prefixOld (Nat.le_of_lt hi)] at est cong out probe ⊢
    rw [prefixOld (Nat.le_of_lt hj)] at stream
    obtain ⟨k, t', c, ik, kj, record, cwnd, ss⟩ :=
      h.2.1 i t ti est cong out probe j x m ij sentOld stream payload
    exact ⟨k, t', c, ik, kj, by rw [atOld (Nat.lt_trans kj hj)]; exact record, cwnd, ss⟩
  · intro i x m received advances recovery episode pc record j seg info ij sent stream payload
    obtain ⟨hj, sentOld⟩ := old_entry_of_snoc sent (notSent seg info)
    have hi : i < tr.length := Nat.lt_trans ij hj
    rw [atOld hi] at received
    rw [prefixOld (Nat.le_of_lt hi)] at advances recovery episode record
    rw [prefixOld (Nat.le_of_lt hj)] at stream
    obtain ⟨k, t, c, ik, kj, old, cwnd⟩ :=
      h.2.2.1 i x m received advances recovery episode pc record j seg info ij sentOld stream payload
    exact ⟨k, t, c, ik, kj, by rw [atOld (Nat.lt_trans kj hj)]; exact old, cwnd⟩
  · intro i t n feedback pc record cap j seg info ij sent stream payload
    obtain ⟨hj, sentOld⟩ := old_entry_of_snoc sent (notSent seg info)
    have hi : i < tr.length := Nat.lt_trans ij hj
    rw [atOld hi] at feedback
    rw [prefixOld (Nat.le_of_lt hi)] at record
    rw [prefixOld (by omega : i + 1 ≤ tr.length)] at cap
    rw [prefixOld (Nat.le_of_lt hj)] at stream
    obtain ⟨k, t', c, ik, kj, old⟩ :=
      h.2.2.2 i t n feedback pc record cap j seg info ij sentOld stream payload
    exact ⟨k, t', c, ik, kj, by rw [atOld (Nat.lt_trans kj hj)]; exact old⟩

/-- An entry without a send, a congestion record or a restart after idle
preserves the existing congestion observations and their ordering. -/
theorem CongestionRecordsOk.snoc_nonSend_nonRecord
    {lcfg : LocalConfig} {p : RtoProfile} {net : Network} {a : Agreed} {tr : List (Entry Message)}
    {e : Entry Message}
    (h : CongestionRecordsOk lcfg p net a tr)
    (notSent : ∀ x m, e ≠ .sent x m) (notRecord : ∀ t c, e ≠ .congestion t c)
    (notRestart : ∀ t c, e ≠ .idleRestart t c := by intro _ _ h; cases h) :
    CongestionRecordsOk lcfg p net a (tr ++ [e]) :=
  h.snoc_nonSend notSent (fun t c existsRecord => (notRecord t c existsRecord).elim)
    (fun t c existsRestart => (notRestart t c existsRestart).elim)

/-- The largest SMSS recorded in congestion entries with index in `(lo, hi]`. -/
def maxSmssInRange (tr : List (Entry Message)) (lo hi : Nat) : Nat :=
  (((List.range tr.length).filter (fun k => lo < k ∧ k ≤ hi)).filterMap fun k =>
    match tr[k]? with
    | some (Entry.congestion _ c) => some c.smss
    | _ => none).foldl max 0

/- RFC 5681 §3.1, verbatim:

  The RECOMMENDED way to increase cwnd during congestion avoidance is
  to count the number of bytes that have been acknowledged by ACKs for
  new data.  (A drawback of this implementation is that it requires
  maintaining an additional state variable.)  When the number of bytes
  acknowledged reaches cwnd, then cwnd can be incremented by up to SMSS
  bytes.  Note that during congestion avoidance, cwnd MUST NOT be

  increased by more than SMSS bytes per RTT.  This method both allows
  TCPs to increase cwnd by one segment per RTT in the face of delayed
  ACKs and provides robustness against ACK Division attacks.
-/

/-- The congestion record that follows `pre` responds to an ordinary ACK of
new data: the last non-reaction entry of `pre` is a receive that moves
SND.UNA (`acksNew`, as in `CongestionStepOk`), and before that receive the
connection was neither in fast recovery nor in a loss episode. RFC 5681 §3.1
bounds the growth of cwnd "during congestion avoidance" per RTT, and that
growth is driven by ACKs of new data. A record after a duplicate ACK, a loss
detection or a retransmission timeout is not counted: fast-recovery
inflation (RFC 5681 §3.2 steps 2-4, RFC 6582 §3.2) is bounded per episode by
`LossRecoveryOk` and per step by `CongestionStepOk`, and the timeout's
cwnd = LW (RFC 5681 §3.1) by `CongestionStepOk` and `CongestionRecordsOk`.
The loss state is read before the trigger: an ACK that ends recovery or a
loss episode is the end of recovery, not congestion avoidance. -/
def caGrowth (a : Agreed) (pre : List (Entry Message)) : Bool :=
  match lastTrigger pre with
  | some (j, .received x _) =>
    acksNew a (proj (pre.take j)) x && !inRecovery a (pre.take j) &&
      (lossEpisode a (pre.take j)).1.isNone
  | _ => false

/-- RFC 5681 §3.1: "Note that during congestion avoidance, cwnd MUST NOT be
increased by more than SMSS bytes per RTT." Between the transmission of a
segment and the ACK that acknowledges it, with the response to that ACK
(`inResponse`), the records made in congestion avoidance (cwnd above
ssthresh, Reno) in response to an ordinary ACK of new data (`caGrowth`)
raise cwnd by at most SMSS in all. Records made in response to a duplicate
ACK, a loss detection or a timer expiry count zero here (RFC 5681 §3.2
steps 2-4 and the timeout's cwnd = LW are bounded by their own rules, see
`caGrowth`); so do records of an ACK that arrives in fast recovery or in a
loss episode, since RFC 6582 §3.2 keeps fast recovery across partial ACKs
("Do not exit the fast recovery procedure"). The ACK acknowledges the
segment's position only if that position stayed outstanding from the
transmission to the ACK: a 32-bit position sent 2^32 octets earlier names a
different octet. -/
def CaPerRttOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i j s n x m, i < j → tr[i]? = some (.sent s n) → tr[j]? = some (.received x m) →
    streamSend a (proj (tr.take i)) s.seg = true →
    (∃ y, occupies s.seg y = true ∧
      (∀ k, i < k → k ≤ j → outstanding (sndState a (proj (tr.take k))) y = true) ∧
      lt32 y (sndState a (proj (tr.take (j + 1)))).una = true) →
    let hi := reactionEnd tr j - 1
    (((List.range tr.length).filter (fun k => i < k ∧ k ≤ hi)).map fun k =>
      match tr[k]?, congestionNow (tr.take k) with
      | some (.congestion _ c), some pc =>
        if cubicOn (tr.take k) = false ∧ pc.ssthresh < pc.cwnd ∧ caGrowth a (tr.take k) = true then
          c.cwnd - pc.cwnd
        else 0
      | _, _ => 0).sum ≤ maxSmssInRange tr i hi

/- RFC 5681 §3.2, verbatim:

  1.  On the first and second duplicate ACKs received at a sender, a
      TCP SHOULD send a segment of previously unsent data per [RFC3042]
      provided that the receiver's advertised window allows, the total
      FlightSize would remain less than or equal to cwnd plus 2*SMSS,
      and that new data is available for transmission.  Further, the
      TCP sender MUST NOT change cwnd to reflect these two segments
      [RFC3042].  Note that a sender using SACK [RFC2018] MUST NOT send
      new data unless the incoming duplicate acknowledgment contains
      new SACK information.
-/

/- RFC 5681 §2, verbatim:

  CONGESTION WINDOW (cwnd): A TCP state variable that limits the amount
     of data a TCP can send.  At any given time, a TCP MUST NOT send
     data with a sequence number higher than the sum of the highest
     acknowledged sequence number and the minimum of cwnd and rwnd.
-/

/- RFC 5681 §3.2, verbatim:

  1.  On the first and second duplicate ACKs received at a sender, a
      TCP SHOULD send a segment of previously unsent data per [RFC3042]
      provided that the receiver's advertised window allows, the total
      FlightSize would remain less than or equal to cwnd plus 2*SMSS,
      and that new data is available for transmission.  Further, the
      TCP sender MUST NOT change cwnd to reflect these two segments
      [RFC3042].  Note that a sender using SACK [RFC2018] MUST NOT send
      new data unless the incoming duplicate acknowledgment contains
      new SACK information.
-/

/- RFC 3042 §2, verbatim:

   Note: If the connection is using selective acknowledgments [RFC2018],
   the data sender MUST NOT send new segments in response to duplicate
   ACKs that contain no new SACK information, as a misbehaving receiver
   can generate such ACKs to trigger inappropriate transmission of data
   segments.
-/

/-- Whether an ACK acknowledging new data has arrived since the connection
entered ESTABLISHED (RFC 5681 §3.1 initial window segment-count bound). -/
def firstDataAcked (a : Agreed) (p : List Event) : Bool :=
  (withPrefix p).any fun pe => match pe.2 with
    | .received r => established a pe.1 && acksNew a pe.1 r
    | _ => false

/-- A payload octet of an actual prior stream transmission is still
outstanding; SYN and FIN sequence positions do not satisfy this observation. -/
def dataOutstanding (a : Agreed) (tr : List (Entry Message)) : Bool :=
  let st := sndState a (proj tr)
  (prefixes tr).any fun pe => match pe.2 with
    | .sent x _ => streamSend a (proj pe.1) x.seg &&
      (List.range x.seg.data.length).any fun i =>
        outstanding st (x.seg.firstDataSeq + UInt32.ofNat i)
    | _ => false

/-- Once actual loss recovery has been entered, the initial segment count
never governs this connection again. Fast recovery is witnessed by the
existing loss episode, whose detection has independent causal obligations.
An RTO qualifies only for outstanding payload in an established connection
with a nonzero effective window, excluding SYN loss and zero-window probes. -/
def recoveryEntered (a : Agreed) (tr : List (Entry Message)) : Bool :=
  (prefixes tr).any fun pe =>
    (established a (proj (pe.1 ++ [pe.2])) && (lossEpisode a (pe.1 ++ [pe.2])).1.isSome) ||
    match pe.2 with
    | .timerExpired _ => established a (proj pe.1) && dataOutstanding a pe.1 &&
      (0 < ((effectiveWindow a (proj pe.1)).map (·.2)).getD 0)
    | _ => false

theorem recoveryEntered_snoc (a : Agreed) (tr : List (Entry Message)) (e : Entry Message)
    (entered : recoveryEntered a tr = true) : recoveryEntered a (tr ++ [e]) = true := by
  unfold recoveryEntered at entered ⊢
  rw [prefixes_append_singleton, List.any_append]
  simp only [entered, Bool.true_or]

theorem recoveryEntered_append (a : Agreed) (tr tail : List (Entry Message))
    (entered : recoveryEntered a tr = true) : recoveryEntered a (tr ++ tail) = true := by
  induction tail generalizing tr with
  | nil => simpa only [List.append_nil] using entered
  | cons e tail ih =>
    simpa only [List.append_assoc, List.singleton_append] using
      ih (tr ++ [e]) (recoveryEntered_snoc a tr e entered)

theorem recoveryEntered_of_lossEpisode (a : Agreed) (tr : List (Entry Message))
    (live : established a (proj tr) = true) (episode : (lossEpisode a tr).1.isSome = true) :
    recoveryEntered a tr = true := by
  induction tr using List.reverseRecOn with
  | nil => simp [lossEpisode, prefixes, prefixesAux] at episode
  | append_singleton init e _ =>
    unfold recoveryEntered
    rw [prefixes_append_singleton, List.any_append]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    simp only [live, episode, Bool.true_and, Bool.true_or, Bool.or_true]

/-- The window bound of `CwndBoundOk` for payload octet `i` of segment `s`
sent after log `q` under congestion state `c`: within SND.UNA + min(cwnd, rwnd)
(RFC 5681 §2); the zero-window probe octet at SND.UNA (MUST-36); a
retransmission of an originally-in-window octet within cwnd (RFC 7323 §2.4
rule 4, RFC 9293 §3.8.6 MAY-7); a Limited Transmit octet within cwnd plus
2*SMSS and rwnd (RFC 3042 §2, RFC 5681 §3.2 step 1); or the retransmission of
the first unacknowledged segment in a loss episode (RFC 6582 §3.2 step 3). -/
def CwndOctetOk (a : Agreed) (q : List (Entry Message)) (s : Segment) (c : CongestionVars)
    (i : Nat) : Prop :=
  let p := proj q
  let st := sndState a p
  let limited := limitedTransmitAllowed a q
  let rwnd := ((peerAckWindow a p).map (·.2)).getD 0
  let y := s.firstDataSeq + UInt32.ofNat i
  (y - st.una).toNat < min c.cwnd rwnd ∨
  (rwnd = 0 ∧ (y - st.una).toNat = 0) ∨
  (sentBefore a p y = true ∧ OrigInWindow a p y ∧ (y - st.una).toNat < c.cwnd) ∨
  (limited = true ∧ sentBefore a p y = false ∧ (y - st.una).toNat < c.cwnd + 2 * c.smss ∧
    (y - st.una).toNat < rwnd) ∨
  ((lossEpisode a q).1.isSome = true ∧ s.firstDataSeq = st.una ∧ sentBefore a p y = true ∧
    (y - st.una).toNat < c.smss)

/-- `CwndOctetOk` decided disjunct by disjunct: named, so that deciding
`CwndBoundOk` on a concrete log stays within the default instance search. -/
instance decCwndOctetOk (a : Agreed) (q : List (Entry Message)) (s : Segment) (c : CongestionVars)
    (i : Nat) : Decidable (CwndOctetOk a q s c i) := by
  unfold CwndOctetOk OrigInWindow
  infer_instance

/-- RFC 5681 §2: "At any given time, a TCP MUST NOT send data with a sequence
number higher than the sum of the highest acknowledged sequence number and
the minimum of cwnd and rwnd." §3.1: the initial window MUST NOT be more than
2, 3, or 4 segments until the first data-acknowledging ACK or entry to loss
recovery, whichever occurs first. RFC 5681 §3.2 step 1: on
the first and second duplicate ACKs a TCP may send previously unsent data
while "the total FlightSize would remain less than or equal to cwnd plus
2*SMSS"; "a sender using SACK [RFC2018] MUST NOT send new data unless the
incoming duplicate acknowledgment contains new SACK information." (RFC 5681 §3.2 step 1) Zero-window
probes (MUST-36) and retransmissions of originally-in-window bytes past a
retracted rwnd (RFC 7323 §2.4 rule 4 / RFC 9293 §3.8.6 MAY-7, still bounded
by cwnd) are exempted from the rwnd cap. RFC 6582 §3.2 step 3: on a partial
ACK in fast recovery, "retransmit the first unacknowledged segment"; the
deflation may leave cwnd below one SMSS, and that retransmission is not
gated by cwnd. RFC 3042 §2: Limited Transmit segments are sent outside cwnd
("The congestion window (cwnd) MUST NOT be changed when these new
segments are transmitted"), so the initial window's segment count does
not count them. -/
def CwndBoundOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x _ =>
      let p := proj pe.1
      streamSend a p x.seg = true → x.seg.data ≠ [] → established a p = true →
      ∃ c, congestionNow pe.1 = some c ∧ x.seg.data.length ≤ c.smss ∧
        (firstDataAcked a p = false → recoveryEntered a pe.1 = false → 0 < newOctets a p x.seg →
          limitedTransmitSend a pe.1 x.seg = false →
          let iwSegs := if synLost p then 1 else initialWindowSegments c.smss
          (((prefixes pe.1).filter fun q => match q.2 with
            | .sent t _ => established a (proj q.1) && streamSend a (proj q.1) t.seg &&
                0 < newOctets a (proj q.1) t.seg && !limitedTransmitSend a q.1 t.seg
            | _ => false).length) < iwSegs) ∧
        ∀ i < x.seg.data.length, CwndOctetOk a pe.1 x.seg c i
    | _ => True

/- Clause 2 uses the floor `max (e.segments / 2) 1`: when
`e.segments = 1`, `length * 2 ≤ 1` would forbid even the single retransmission
needed to repair the lost segment (`k = i` already gives `length ≥ 1`), whereas
RFC 5681 §3.1 equation (4) (`ssthresh = max (FlightSize / 2, 2*SMSS)`) shows
the halving rule never intends a zero send allowance.

RFC text (verbatim):
RFC 5681 4.3:
  Second, until all lost segments in the window of data in question are
  repaired, the number of segments transmitted in each RTT MUST be no
  more than half the number of outstanding segments when the loss was
  detected.

RFC 5681 3.1:
  ssthresh = max (FlightSize / 2, 2*SMSS)            (4)
-/
/-- The least RTT sample observed in `tr` so far (ms), or `none` before the
first RTT sample. Any interval shorter than `minRttSample` lies strictly inside
one RTT (RFC 5681 §4.3 per-RTT recovery transmission bound). -/
def minRttSample (tr : List (Entry Message)) : Option Nat :=
  tr.foldl (fun acc e => match e with
    | .rtt _ r => some (match acc with | none => r | some m => min m r)
    | _ => acc) none

/-- A processed ACK covers a segment's starting position cumulatively or
with an accepted in-flight SACK block. -/
def recoveryAckCovers (a : Agreed) (tr : List (Entry Message)) (x : Rx)
    (y : UInt32) : Bool :=
  let p := proj tr
  let before := sndState a p
  let after := sndState a (p ++ [.received x])
  x.d.action == .process && x.seg.header.flags.ack && outstanding before y &&
    (lt32 y after.una ||
      (sackAgreed p && le32 x.seg.header.ack before.nxt &&
        (x.seg.sackValues.flatten.any fun b =>
          lt32 before.una b.left && le32 b.right before.nxt && b.holds y)))

/-- The ACK covers the starting position of a segment sent in the interval,
including a retransmission. -/
def recoveryRoundAck (a : Agreed) (tr : List (Entry Message)) (start stop : Nat)
    (x : Rx) : Bool :=
  (List.range stop).any fun k =>
    decide (start ≤ k) &&
      match tr[k]? with
      | some (.sent z _) => streamSend a (proj (tr.take k)) z.seg &&
          decide (0 < z.seg.segLen) && recoveryAckCovers a (tr.take stop) x z.seg.header.seq
      | _ => false

/-- RFC 6298 defaults for standalone recovery traces. -/
def recoveryRtoProfile : RtoProfile :=
  { alpha := 1 / 8, beta := 1 / 4, granularity := 1, initial := 1000, floor := 1000, cap := none }

/-- Count the episode's sends until a received segment acknowledges a
segment sent in the interval, or the observed prefix ends. With negotiated
SACK, a received segment can also close the interval after one smoothed
round trip, with a one millisecond minimum. -/
def recoveryRoundBound (a : Agreed) (tr : List (Entry Message)) (i : Nat)
    (rto : RtoProfile := recoveryRtoProfile) : Bool :=
  match tr[i]?, (lossEpisode a (tr.take i)).1 with
  | some (.sent x _), some ep =>
    let stream := streamSend a (proj (tr.take i)) x.seg && decide (0 < x.seg.segLen)
    if !stream then true else
    let prior := tr.take i
    let marker := lossEpisodeStart a prior
    let smoothed := (rtoAfter rto a prior).estimate.map Prod.fst
    let roundTrip := max 1 (smoothed.getD rto.initial)
    let elapsed := fun (y : Rx) =>
      sackAgreed (proj prior) && decide ((x.t : Rat) + roundTrip ≤ (y.t : Rat))
    let endIndex := ((List.range tr.length).find? fun j =>
      decide (i < j) &&
        match tr[j]? with
        | some (.received y _) => recoveryRoundAck a tr i j y || elapsed y
        | _ => false).getD tr.length
    let count := ((List.range endIndex).filter fun k =>
      decide (i ≤ k) &&
        match tr[k]? with
        | some (.sent y _) => streamSend a (proj (tr.take k)) y.seg &&
            decide (0 < y.seg.segLen) && (lossEpisodeStart a (tr.take k) == marker)
        | _ => false).length
    decide (count ≤ max (ep.segments / 2) 1)
  | _, _ => true

/-- Every prefix of a loss-recovery round respects the original flight cap. -/
def RecoveryRoundOk (a : Agreed) (tr : List (Entry Message))
    (rto : RtoProfile := recoveryRtoProfile) : Prop :=
  ((List.range tr.length).all (fun i => recoveryRoundBound a tr i rto)) = true

private theorem recoveryRoundAck_snoc {a : Agreed} {tr : List (Entry Message)}
    {e : Entry Message} {start stop : Nat} {x : Rx} (hstop : stop ≤ tr.length) :
    recoveryRoundAck a (tr ++ [e]) start stop x = recoveryRoundAck a tr start stop x := by
  unfold recoveryRoundAck
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor <;> rintro ⟨k, hk, h⟩ <;> refine ⟨k, hk, ?_⟩
  all_goals
    have hlt := List.mem_range.mp hk
    have hktr : k < tr.length := Nat.lt_of_lt_of_le hlt hstop
    simp only [List.getElem?_append_left hktr, List.take_append_of_le_length (Nat.le_of_lt hktr),
      List.take_append_of_le_length hstop] at *
    exact h

private theorem recoveryRoundBound_snoc_noStreamSend {a : Agreed} {tr : List (Entry Message)}
    {e : Entry Message} {i : Nat} {rto : RtoProfile} (hi : i < tr.length)
    (he : ∀ s n, e = .sent s n → streamSend a (proj tr) s.seg = false) :
    recoveryRoundBound a (tr ++ [e]) i rto = recoveryRoundBound a tr i rto := by
  rw [recoveryRoundBound, recoveryRoundBound, List.getElem?_append_left hi,
    List.take_append_of_le_length (Nat.le_of_lt hi)]
  cases h : tr[i]? with
  | none => rfl
  | some entry =>
    cases entry <;> try rfl
    rename_i x n
    cases hLoss : (lossEpisode a (tr.take i)).1 with
    | none => rfl
    | some ep =>
      let smoothed := (rtoAfter rto a (tr.take i)).estimate.map Prod.fst
      let roundTrip := max 1 (smoothed.getD rto.initial)
      let feedback (log : List (Entry Message)) (j : Nat) :=
        decide (i < j) &&
          match log[j]? with
          | some (.received y _) =>
            recoveryRoundAck a log i j y ||
              (sackAgreed (proj (tr.take i)) &&
                decide ((x.t : Rat) + roundTrip ≤ (y.t : Rat)))
          | _ => false
      let sends (log : List (Entry Message)) (k : Nat) :=
        decide (i ≤ k) &&
          match log[k]? with
          | some (.sent y _) => streamSend a (proj (log.take k)) y.seg &&
              decide (0 < y.seg.segLen) && (lossEpisodeStart a (log.take k) == lossEpisodeStart a (tr.take i))
          | _ => false
      have hfeedback : (List.range tr.length).find? (feedback (tr ++ [e])) =
          (List.range tr.length).find? (feedback tr) := by
        apply List.find?_congr
        intro j hj
        have hjlt := List.mem_range.mp hj
        simp only [feedback, List.getElem?_append_left hjlt, recoveryRoundAck_snoc (Nat.le_of_lt hjlt)]
      have hsends : ∀ stop ≤ tr.length,
          ((List.range stop).filter (sends (tr ++ [e]))) = (List.range stop).filter (sends tr) := by
        intro stop hstop
        apply List.filter_congr
        intro k hk
        have hktr := Nat.lt_of_lt_of_le (List.mem_range.mp hk) hstop
        simp only [sends, List.getElem?_append_left hktr, List.take_append_of_le_length (Nat.le_of_lt hktr)]
      have hlast : sends (tr ++ [e]) tr.length = false := by
        simp only [sends, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        cases e <;> simp [he]
      have hcounts :
          (List.range (((List.range (tr ++ [e]).length).find? (feedback (tr ++ [e]))).getD
              (tr ++ [e]).length)).filter (sends (tr ++ [e])) =
          (List.range (((List.range tr.length).find? (feedback tr)).getD tr.length)).filter (sends tr) := by
        rw [List.length_append, List.length_singleton, List.range_succ, List.find?_append, hfeedback]
        cases hfound : (List.range tr.length).find? (feedback tr) with
        | some stop =>
          have hstop := Nat.le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some hfound))
          simpa using hsends stop hstop
        | none =>
          cases hfinal : feedback (tr ++ [e]) tr.length with
          | true => simpa [List.find?_cons, hfinal] using hsends tr.length (Nat.le_refl _)
          | false =>
            simpa [List.find?_cons, hfinal, List.range_succ, List.filter_append, hlast] using
              hsends tr.length (Nat.le_refl _)
      change (if !(streamSend a (proj (tr.take i)) x.seg && decide (0 < x.seg.segLen)) then true else
          decide (((List.range (((List.range (tr ++ [e]).length).find? (feedback (tr ++ [e]))).getD
            (tr ++ [e]).length)).filter (sends (tr ++ [e]))).length ≤ max (ep.segments / 2) 1)) =
        (if !(streamSend a (proj (tr.take i)) x.seg && decide (0 < x.seg.segLen)) then true else
          decide (((List.range (((List.range tr.length).find? (feedback tr)).getD tr.length)).filter
            (sends tr)).length ≤ max (ep.segments / 2) 1))
      rw [hcounts]

/-- Appending a receive can close a recovery round. An entry without a
stream send leaves every checked round's transmission count unchanged. -/
theorem recoveryRoundOk_snoc_noStreamSend {a : Agreed} {tr : List (Entry Message)}
    {e : Entry Message} {rto : RtoProfile} (h : RecoveryRoundOk a tr rto)
    (he : ∀ s n, e = .sent s n → streamSend a (proj tr) s.seg = false) :
    RecoveryRoundOk a (tr ++ [e]) rto := by
  unfold RecoveryRoundOk at h ⊢
  apply List.all_eq_true.mpr
  intro i hi
  have hle : i ≤ tr.length := by
    have := List.mem_range.mp hi
    simpa using this
  rcases Nat.lt_or_eq_of_le hle with hlt | rfl
  · rw [recoveryRoundBound_snoc_noStreamSend hlt he]
    exact List.all_eq_true.mp h i (List.mem_range.mpr hlt)
  · simp only [recoveryRoundBound, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    cases e <;> try rfl
    rename_i x m
    have control := he x m rfl
    cases (lossEpisode a tr).1
    · rfl
    · simp [control]

/-- An entry that transmits no segment preserves the recovery-round bound. -/
theorem recoveryRoundOk_snoc_nonSend {a : Agreed} {tr : List (Entry Message)}
    {e : Entry Message} {rto : RtoProfile} (h : RecoveryRoundOk a tr rto)
    (he : ∀ s n, e ≠ .sent s n) : RecoveryRoundOk a (tr ++ [e]) rto :=
  recoveryRoundOk_snoc_noStreamSend h (fun s n sent => (he s n sent).elim)

/-- The end of the minimum-RTT window from `i` by acknowledgment: the first
received entry after `i` that acknowledges, cumulatively or by SACK, the start
of a segment sent from `i` on (`recoveryRoundAck`, as `recoveryRoundBound`
reads it), or the log's end. -/
def recoveryAckEndAt (a : Agreed) (tr : List (Entry Message)) (i j : Nat) : Bool :=
  decide (i < j) &&
    match tr[j]? with
    | some (.received y _) => recoveryRoundAck a tr i j y
    | _ => false

/-- The first entry at which `recoveryAckEndAt` holds, or the log's end. -/
def recoveryAckEnd (a : Agreed) (tr : List (Entry Message)) (i : Nat) : Nat :=
  ((List.range tr.length).find? (recoveryAckEndAt a tr i)).getD tr.length

/-- The stream sends with octets of the loss episode running at `i`, from `i`
on, sent before `t + r` and before an acknowledgment of a segment sent from
`i` on (`recoveryAckEnd`): the sends of one round trip when `r` is the least
RTT sample (RFC 5681 §4.3). -/
def minRttWindowCount (a : Agreed) (tr : List (Entry Message)) (i t r : Nat) : Nat :=
  ((List.range (recoveryAckEnd a tr i)).filter fun k => decide (i ≤ k) &&
    match tr[k]? with
    | some (.sent z _) => decide (z.t < t + r) &&
        streamSend a (proj (tr.take k)) z.seg && decide (0 < z.seg.segLen) &&
        (lossEpisodeStart a (tr.take k) == lossEpisodeStart a (tr.take i))
    | _ => false).length

private theorem recoveryAckEnd_snoc_le {a : Agreed} {tr : List (Entry Message)}
    {e : Entry Message} {i : Nat} :
    recoveryAckEnd a (tr ++ [e]) i = recoveryAckEnd a tr i ∨
      (recoveryAckEnd a tr i = tr.length ∧ recoveryAckEnd a (tr ++ [e]) i = tr.length + 1) := by
  unfold recoveryAckEnd
  rw [List.length_append, List.length_singleton, List.range_succ, List.find?_append]
  have hc : (List.range tr.length).find? (recoveryAckEndAt a (tr ++ [e]) i) =
      (List.range tr.length).find? (recoveryAckEndAt a tr i) := by
    apply List.find?_congr
    intro j hj
    have hjlt := List.mem_range.mp hj
    simp only [recoveryAckEndAt, List.getElem?_append_left hjlt,
      recoveryRoundAck_snoc (Nat.le_of_lt hjlt)]
  rw [hc]
  cases hf : (List.range tr.length).find? (recoveryAckEndAt a tr i) with
  | some j => left; rfl
  | none =>
    cases hl : recoveryAckEndAt a (tr ++ [e]) i tr.length with
    | true => left; simp [hl]
    | false => right; simp [hl]

/-- Appending an entry that is no stream send keeps every minimum-RTT window's
count. -/
theorem minRttWindowCount_snoc_noStreamSend {a : Agreed} {tr : List (Entry Message)}
    {e : Entry Message} {i t r : Nat} (hi : i < tr.length)
    (he : ∀ s n, e = .sent s n → streamSend a (proj tr) s.seg = false) :
    minRttWindowCount a (tr ++ [e]) i t r = minRttWindowCount a tr i t r := by
  unfold minRttWindowCount
  have hle : recoveryAckEnd a tr i ≤ tr.length := by
    unfold recoveryAckEnd
    cases hf : (List.range tr.length).find? (recoveryAckEndAt a tr i) with
    | none => simp
    | some j =>
      have := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      simp only [Option.getD_some]; omega
  have hcongr : ∀ stop, stop ≤ tr.length →
      ((List.range stop).filter fun k => decide (i ≤ k) &&
        match (tr ++ [e])[k]? with
        | some (.sent z _) => decide (z.t < t + r) &&
            streamSend a (proj ((tr ++ [e]).take k)) z.seg && decide (0 < z.seg.segLen) &&
            (lossEpisodeStart a ((tr ++ [e]).take k) == lossEpisodeStart a ((tr ++ [e]).take i))
        | _ => false) =
      ((List.range stop).filter fun k => decide (i ≤ k) &&
        match tr[k]? with
        | some (.sent z _) => decide (z.t < t + r) &&
            streamSend a (proj (tr.take k)) z.seg && decide (0 < z.seg.segLen) &&
            (lossEpisodeStart a (tr.take k) == lossEpisodeStart a (tr.take i))
        | _ => false) := by
    intro stop hstop
    apply List.filter_congr
    intro k hk
    have hk' := Nat.lt_of_lt_of_le (List.mem_range.mp hk) hstop
    simp only [List.getElem?_append_left hk', List.take_append_of_le_length (Nat.le_of_lt hk'),
      List.take_append_of_le_length (Nat.le_of_lt hi)]
  rcases recoveryAckEnd_snoc_le (a := a) (tr := tr) (e := e) (i := i) with h | ⟨h1, h2⟩
  · rw [h, hcongr _ hle]
  · rw [h2, h1, List.range_succ, List.filter_append, hcongr _ (Nat.le_refl _)]
    have hlast : ((tr.length :: []).filter fun k => decide (i ≤ k) &&
        match (tr ++ [e])[k]? with
        | some (.sent z _) => decide (z.t < t + r) &&
            streamSend a (proj ((tr ++ [e]).take k)) z.seg && decide (0 < z.seg.segLen) &&
            (lossEpisodeStart a ((tr ++ [e]).take k) == lossEpisodeStart a ((tr ++ [e]).take i))
        | _ => false) = [] := by
      simp only [List.filter_cons, List.filter_nil, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, List.take_left' rfl]
      cases e with
      | sent z n => simp [he z n rfl]
      | _ => simp
    rw [hlast, List.append_nil]

/-- Appending entries that send nothing keeps every minimum-RTT window's count. -/
theorem minRttWindowCount_append_noSend {a : Agreed} {tr es : List (Entry Message)}
    {i t r : Nat} (hi : i < tr.length) (hes : ∀ e ∈ es, ∀ s n, e ≠ .sent s n) :
    minRttWindowCount a (tr ++ es) i t r = minRttWindowCount a tr i t r := by
  induction es using List.reverseRecOn with
  | nil => simp
  | append_singleton l e ih =>
    rw [← List.append_assoc, minRttWindowCount_snoc_noStreamSend
      (by simp only [List.length_append]; omega)
      (fun s n h => absurd h (hes e (by simp) s n))]
    exact ih (fun e' he' => hes e' (by simp [he']))

/-- RFC 5681 §4.3, the general principles of loss recovery algorithms.

* "when the first loss in a window of data is detected, ssthresh MUST be set
  to no more than the value given by equation (4)": the immediate reaction
  burst after the first `lossDetected` of an episode includes a congestion
  record with ssthresh at most equation (4) over the FlightSize then.
* "until all lost segments in the window of data in question are repaired,
  the number of segments transmitted in each RTT MUST be no more than half
  the number of outstanding segments when the loss was detected": between
  an episode send and the first acknowledgment covering the start of a
  segment sent in the round, at most `max (e.segments / 2) 1` segments go
  out. With SACK, an arriving segment also ends the interval once the
  send is at least one smoothed RTT old (at least one millisecond).
  The initial RTO supplies the interval until the estimator has a sample.
  The floor
  `1` is the minimum needed to retransmit the lost segment when `e.segments = 1`,
  consistent with equation (4)'s non-zero floor.
* "after all loss in the given window of segments has been successfully
  retransmitted, cwnd MUST be set to no more than ssthresh and congestion
  avoidance MUST be used to further increase cwnd": the immediate reaction
  burst after the repairing ACK includes a congestion record with cwnd at
  most ssthresh; then, until the next loss or timeout, cwnd grows by at most
  SMSS per ACK and at most SMSS between a segment's transmission and its ACK.
* RFC 5681 4.3: "Loss in two successive windows of data, or the loss of a retransmission,
  should be taken as two indications of congestion and, therefore, cwnd
  (and ssthresh) MUST be lowered twice in this case": a loss detected of a
  position sent again during the episode (a retransmission), or the first
  loss of an episode at a position in the window immediately succeeding the
  previous episode, is followed in its immediate reaction burst by a
  congestion record that lowers cwnd and ssthresh again (subject to RFC 5681's
  `SMSS` and `2*SMSS` floors), with ssthresh at most equation (4).

Clauses 4 and 5 of `LossRecoveryOk` hold after a repairing ACK until the
next loss detection, RTO expiry, or subsequent `cwnd` reduction after the
repairing ACK's reaction burst (e.g., an RFC 5681 §4.1 idle restart setting
`cwnd ≤ RW < ssthresh`, after which §3.1 slow start resumes:
"Therefore, a TCP SHOULD set cwnd to no more than RW before beginning
transmission if the TCP has not sent data in an interval exceeding the
retransmission timeout", RFC 5681 §4.1). -/
def LossRecoveryOk (a : Agreed) (tr : List (Entry Message))
    (rto : RtoProfile := recoveryRtoProfile) : Prop :=
  (∀ i t y, tr[i]? = some (.lossDetected t y) → reactionEnd tr i < tr.length →
    (lossEpisode a (tr.take i)).1 = none →
    ∃ k t' c, i < k ∧ k < reactionEnd tr i ∧ tr[k]? = some (.congestion t' c) ∧
      c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a (proj (tr.take i))) c.smss) ∧
  RecoveryRoundOk a tr rto ∧
  (∀ i x m, tr[i]? = some (.received x m) → repairs a (tr.take i) x = true →
    reactionEnd tr i < tr.length →
    ∃ k t c, i < k ∧ k < reactionEnd tr i ∧ tr[k]? = some (.congestion t c) ∧ c.cwnd ≤ c.ssthresh) ∧
  (∀ i x m, tr[i]? = some (.received x m) → repairs a (tr.take i) x = true →
    ∀ k t c, reactionEnd tr i ≤ k → tr[k]? = some (.congestion t c) →
    cubicOn (tr.take k) = false →
    (∀ j, i < j → j < k → ∀ e, tr[j]? = some e →
      (match e with
       | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
       | .congestion _ c' =>
           reactionEnd tr i ≤ j →
           ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
       | _ => True)) →
    ∀ pc, congestionNow (tr.take k) = some pc →
      c.cwnd ≤ pc.cwnd + c.smss) ∧
  (∀ i j s n x m, tr[i]? = some (.received x m) → repairs a (tr.take i) x = true →
    ∀ i' , i < i' → i' < j → tr[i']? = some (.sent s n) →
    streamSend a (proj (tr.take i')) s.seg = true →
    ∀ x' m', tr[j]? = some (.received x' m') →
    (∃ y, occupies s.seg y = true ∧
      (∀ k, i' < k → k ≤ j → outstanding (sndState a (proj (tr.take k))) y = true) ∧
      lt32 y (sndState a (proj (tr.take (j + 1)))).una = true) →
    let hi := reactionEnd tr j - 1
    (∀ k, i < k → k ≤ hi → ∀ e, tr[k]? = some e →
      (match e with
       | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
       | .congestion _ c' =>
           reactionEnd tr i ≤ k →
           ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
       | _ => True)) →
    (((List.range tr.length).filter (fun k => i' < k ∧ k ≤ hi)).map fun k =>
      match tr[k]?, congestionNow (tr.take k) with
      | some (.congestion _ c), some pc =>
        if cubicOn (tr.take k) = false then c.cwnd - pc.cwnd else 0
      | _, _ => 0).sum ≤ maxSmssInRange tr i' hi) ∧
  (∀ i t y, tr[i]? = some (.lossDetected t y) → reactionEnd tr i < tr.length →
    let p := proj (tr.take i)
    let ep := lossEpisode a (tr.take i)
    ((ep.1.isSome ∧ 1 < sendCount a p y) ∨
      (ep.1.isNone ∧ ∃ w, ep.2 = some w ∧ le32 w.start y = true ∧ lt32 y w.windowEnd = true)) →
    ∃ k t' c pc, i < k ∧ k < reactionEnd tr i ∧ tr[k]? = some (.congestion t' c) ∧
      congestionNow (tr.take i) = some pc ∧
      (c.cwnd < pc.cwnd ∨ pc.cwnd ≤ c.smss) ∧ (c.ssthresh < pc.ssthresh ∨ pc.ssthresh ≤ 2 * c.smss) ∧
      c.cwnd ≤ (if cubicOn (tr.take i) then c.ssthresh else max (pc.cwnd / 2) c.smss) ∧
      c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a p) c.smss) ∧
  (∀ i s n e r, tr[i]? = some (.sent s n) →
    streamSend a (proj (tr.take i)) s.seg = true → (lossEpisode a (tr.take i)).1 = some e →
    minRttSample (tr.take i) = some r → 0 < s.seg.segLen →
    minRttWindowCount a tr i s.t r ≤ max (e.segments / 2) 1)

/- RFC 3168 §5, verbatim:

  Upon the receipt by an ECN-Capable transport of a single CE packet,
  the congestion control algorithms followed at the end-systems MUST be
  essentially the same as the congestion control response to a *single*
  dropped packet.  For example, for ECN-Capable TCP the source TCP is
  required to halve its congestion window for any window of data
  containing either a packet drop or an ECN indication.
-/

/-- Whether the `.congestion` entry immediately following `pre` is a
fast-recovery or loss-episode (including NewReno partial-ACK) deflation of
artificial dupACK inflation rather than a new congestion reduction
(RFC 5681 §3.2 step 6, §4.3; RFC 3168 §6.1.2). With SACK, the recovery
machinery adjusts the window on every ACK in loss recovery, a duplicate one
included (RFC 6675 §5 step C: "cwnd - pipe >= 1 SMSS"; the pipe limit, like
Linux PRR, RFC 6937 §3); that change is recovery deflation too, not a new
response to congestion. -/
def isRecoveryDeflation (a : Agreed) (pre : List (Entry Message)) : Bool :=
  match lastTrigger pre with
  | some (j, .received x _) =>
    !(pre.drop (j + 1)).any Entry.isCongestion &&
    (acksNew a (proj (pre.take j)) x || sackAgreed (proj (pre.take j))) &&
    (inRecovery a (pre.take j) || (lossEpisode a (pre.take j)).1.isSome)
  | _ => false

/- RFC 3168 §5, verbatim:

  Upon the receipt by an ECN-Capable transport of a single CE packet,
  the congestion control algorithms followed at the end-systems MUST be
  essentially the same as the congestion control response to a *single*
  dropped packet.
-/

/-- The reaction that follows `pre` answers a congestion signal: a processed
ECN-Echo ACK on a connection that may mark (RFC 3168 §6.1.2), a third
duplicate ACK that enters fast retransmit (RFC 5681 §3.2, RFC 6582 §3.2), a
retransmission timer expiry (RFC 5681 §3.1) or a loss detection (RFC 5681
§4.3). RFC 3168 §6.1.2 lets a sender skip a second reaction in the same
window ("TCP should not react to congestion indications more than once every
window of data"), so only a reaction to congestion makes the window
"reduced"; a cut for another reason (an idle restart, a voluntary cut) is
not a response to a dropped packet (RFC 3168 §5). -/
def congestionSignal (a : Agreed) (pre : List (Entry Message)) : Bool :=
  match lastTrigger pre with
  | some (j, .received x _) =>
    (x.d.action == .process && x.seg.header.flags.ece && ecnMayMark (proj (pre.take j))) ||
      entersFastRecovery a (pre.take j) x
  | some (_, .timerExpired _) | some (_, .lossDetected _ _) => true
  | _ => false

/-- A committed SYN,ACK repeats our outstanding handshake at its original wire sequence. -/
def repeatsOutstandingSynAck (a : Agreed) (p : List Event) (s : Segment) : Bool :=
  s.isSynAck && !(sndState a p).synAcked &&
    (ourSyns p).any (fun previous => previous.isSynAck && previous.header.seq == s.header.seq)

/-- Unbounded stream offset (`sentNew`) at the most recent congestion window
reduction in `tr` (`.timerExpired _`, `.lossDetected _ _`, and, when they
answer a congestion signal (`congestionSignal`), `.wire (.cwndReduced _)` and
non-deflation `.congestion` reductions; and `cwnd ≤ smss` congestion
responses to a fresh `ECE = 1`). Safe across 32-bit sequence wraparound (RFC 3168
§§5, 6.1.2).

An echo is fresh when no reduction already covers its window on the history
before the triggering ACK (`reducedThisWindow` of `pe.1.take j` is false):
TCP "should not react to congestion indications more than once every window
of data" (RFC 3168 §6.1.2), so a `cwnd ≤ smss` record after a stale echo (for example recovery deflation
during the fast-retransmit window) is no new reduction. The scan carries the
prior offset `acc`; only reactions lie between the trigger and the record, and
they add no sent octets, so a reduction among them leaves the same offset
either way. -/
def lastReductionOffset (a : Agreed) (tr : List (Entry Message)) : Option Nat :=
  (prefixes tr).foldl (fun acc pe => match pe.2 with
    | .sent tx _ =>
        if repeatsOutstandingSynAck a (proj pe.1) tx.seg then some (sentNew a pe.1) else acc
    | .wire (.cwndReduced _) =>
        if congestionSignal a pe.1 then some (sentNew a pe.1) else acc
    | .timerExpired _ | .lossDetected _ _ =>
        some (sentNew a pe.1)
    | .congestion _ c =>
        match congestionNow pe.1 with
        | some pc =>
          let strictDrop := decide (c.cwnd < pc.cwnd) && !isRecoveryDeflation a pe.1 &&
            congestionSignal a pe.1
          let floorEce := decide (c.cwnd ≤ c.smss) &&
            (match lastTrigger pe.1 with
             | some (j, .received x _) =>
               x.d.action == .process && x.seg.header.flags.ece && ecnMayMark (proj (pe.1.take j)) &&
                 (match acc with
                  | some off => !(decide (ackedStreamOffset a (proj (pe.1.take j)) < off ∨
                      sentNew a (pe.1.take j) ≤ off))
                  | none => true)
             | some (_, .timerExpired _) => true
             | _ => false)
          if strictDrop || floorEce then some (sentNew a pe.1) else acc
        | none => acc
    | _ => acc) none

theorem lastReductionOffset_sent (a : Agreed) (p : List (Entry Message)) (tx : Tx) (more : SendMore) :
    lastReductionOffset a (p ++ [.sent tx more]) =
      if repeatsOutstandingSynAck a (proj p) tx.seg then some (sentNew a p) else lastReductionOffset a p := by
  unfold lastReductionOffset
  rw [prefixes_append_singleton, List.foldl_append]
  rfl

/-- Whether a congestion reduction has already occurred in the current flight
window: either bytes from that window remain unacknowledged
(`ackedStreamOffset < off`) or no new data has been transmitted since that
reduction (`sentNew ≤ off`), in unbounded `Nat` (RFC 3168 §6.1.2 "more
than once every window of data"). -/
def reducedThisWindow (a : Agreed) (tr : List (Entry Message)) : Bool :=
  match lastReductionOffset a tr with
  | some off => decide (ackedStreamOffset a (proj tr) < off ∨ sentNew a tr ≤ off)
  | none => false

/- RFC 3168 §6.1.2, verbatim:

  TCP should not react to congestion indications more than once every
  window of data (or more loosely, more than once every round-trip
  time). That is, the TCP sender's congestion window should be reduced
  only once in response to a series of dropped and/or CE packets from a
  single window of data.
-/

/- RFC 3168 §6.1.2, verbatim:

  After the source TCP reduces its congestion window in response to a
  CE packet, incoming acknowledgments that continue to arrive can
  "clock out" outgoing packets as allowed by the reduced congestion
  window.  If the congestion window consists of only one MSS (maximum
  segment size), and the sending TCP receives an ECN-Echo ACK packet,
  then the sending TCP should in principle still reduce its congestion
  window in half. However, the value of the congestion window is
  bounded below by a value of one MSS.  If the sending TCP were to
  continue to send, using a congestion window of 1 MSS, this results in
  the transmission of one packet per round-trip time.  It is necessary
  to still reduce the sending rate of the TCP sender even further, on
  receipt of an ECN-Echo packet when the congestion window is one.  We
  use the retransmit timer as a means of reducing the rate further in
  this circumstance.  Therefore, the sending TCP MUST reset the
  retransmit timer on receiving the ECN-Echo packet when the congestion
  window is one.  The sending TCP will then be able to send a new
  packet only when the retransmit timer expires.
-/

/-- The expiry that permits traffic after a one-segment ECN pacing hold. -/
def Entry.ecnHoldExpiry? : Entry Message → Option Nat
  | .timerExpired t | .ecnHoldReleased t => some t
  | _ => none

/-- A record that leaves the hold in place cannot supply a new expiry. -/
theorem ecnHoldExpiry_snoc_lt {tr : List (Entry Message)} {e : Entry Message} {i t : Nat}
    (found : (tr ++ [e])[i]?.bind Entry.ecnHoldExpiry? = some t)
    (kept : e.ecnHoldExpiry? = none) : i < tr.length := by
  by_contra! notBefore
  rw [List.getElem?_append_right notBefore] at found
  by_cases atEnd : i = tr.length
  · subst i
    simp [kept] at found
  · have past : 1 ≤ i - tr.length := by omega
    rw [List.getElem?_eq_none (by simpa using past)] at found
    cases found

/-- RFC 3168 §6.1.2: "the sending TCP MUST reset the retransmit timer on
receiving the ECN-Echo packet when the congestion window is one. The
sending TCP will then be able to send a new packet only when the
retransmit timer expires." Subject to RFC 3168 §6.1.2's once-per-window
rule (`reducedThisWindow = false`), after a fresh ECN-Echo ACK arrives
with cwnd at one segment: (1) new data (`0 < newOctets`, not retransmissions
or FIN) goes out only after a timer expiry at least one RTO after that ACK,
and (2) the retransmit timer cannot expire earlier than `x.t + RTO` after
that fresh ECE ACK. Repeated ECE echoes for the same window do not push
the retransmit timer again. -/
def EceTimerOk (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  (∀ i x m, tr[i]? = some (.received x m) → x.d.action = .process →
    x.seg.header.flags.ece = true → ecnMayMark (proj (tr.take i)) = true →
    reducedThisWindow a (tr.take i) = false →
    ∀ c, congestionNow (tr.take i) = some c → c.cwnd ≤ c.smss →
    ∀ j s n, i < j → tr[j]? = some (.sent s n) → 0 < newOctets a (proj (tr.take j)) s.seg →
      ∃ k t, i < k ∧ k < j ∧ (tr[k]?.bind Entry.ecnHoldExpiry?) = some t ∧
        (x.t : Rat) + rtoAtReaction p a tr i ≤ (t : Rat)) ∧
  (∀ i x m, tr[i]? = some (.received x m) → x.d.action = .process →
    x.seg.header.flags.ece = true → ecnMayMark (proj (tr.take i)) = true →
    reducedThisWindow a (tr.take i) = false →
    ∀ c, congestionNow (tr.take i) = some c → c.cwnd ≤ c.smss →
    ∀ k t, i < k → (tr[k]?.bind Entry.ecnHoldExpiry?) = some t →
      (∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
        e'.ecnHoldExpiry? = none) →
      (x.t : Rat) + rtoAtReaction p a tr i ≤ (t : Rat))

/-- RFC 3168 §5 / §6.1.2 (MUST): when an ECN-capable sender (`ecnMayMark = true`)
receives a processed ACK with `ECE = 1` in `ESTABLISHED`, unless a congestion
reduction already occurred in the current window of data, it MUST reduce
`ssthresh` (per equation (4)) and halve `cwnd` (down to at least `SMSS`) before
sending any subsequent data segment. The SHOULD NOT clause against increasing
`cwnd` on an `ECE = 1` ACK is `EcnNoIncreaseOk` in `EndpointRecommended`, so
RFC 5681 §3.2 step-4 dup-ACK inflation in fast recovery is never blocked. -/
def EcnResponseOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i x m pc, tr[i]? = some (.received x m) → x.d.action = .process →
    x.seg.header.flags.ece = true → established a (proj (tr.take i)) = true →
    ecnMayMark (proj (tr.take i)) = true → congestionNow (tr.take i) = some pc →
    reducedThisWindow a (tr.take i) = false →
    ∀ j s n, i < j → tr[j]? = some (.sent s n) →
      streamSend a (proj (tr.take j)) s.seg = true → s.seg.data ≠ [] →
      ∃ k t' c, i < k ∧ k < j ∧ tr[k]? = some (.congestion t' c) ∧
        c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a (proj (tr.take i))) c.smss ∧
        c.cwnd ≤ (if cubicOn (tr.take i) then
            max (7 * flightSize a (proj (tr.take i)) / 10) c.smss
          else max (pc.cwnd / 2) c.smss)

/- RFC 3168 §6.1.2, verbatim:

  When an ECN-Capable TCP sender reduces its congestion window for any
  reason (because of a retransmit timeout, a Fast Retransmit, or in
  response to an ECN Notification), the TCP sender sets the CWR flag in
  the TCP header of the first new data packet sent after the window
  reduction.
-/

/-- RFC 3168 §§6.1.1, 6.1.2: once ECT has been set on the connection, every
congestion reduction (excluding fast-recovery exit deflation, and including
timeout or fresh processed `ECE = 1` at `cwnd ≤ smss`) emits
`.wire (.cwndReduced _)` before the next new non-probe data segment is sent
(so `cwrPending` becomes `true` and `SendRules` sets `CWR`); a cut to no less
than the old window rescaled to the new SMSS (`pc.cwnd * c.smss / pc.smss`,
rounded down: the path-MTU rescale of the initial window) is no reduction; and every
`.wire (.cwndReduced _)` must be justified by a fresh reduction, timeout,
loss, or fresh processed `ECE = 1` (`reducedThisWindow = false`) since the
previous `.wire (.cwndReduced _)` (preventing repeated fake `CWR = 1`). -/
def CwndReducedOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  (∀ i t c pc, tr[i]? = some (.congestion t c) → congestionNow (tr.take i) = some pc →
    (c.cwnd < pc.cwnd ∧ c.cwnd < pc.cwnd * c.smss / pc.smss) → isRecoveryDeflation a (tr.take i) = false →
    ectEver (proj (tr.take i)) = true →
    ∀ j x m, i < j → tr[j]? = some (.sent x m) →
      x.seg.header.flags.syn = false → newData a (proj (tr.take j)) x.seg = true →
      isProbe a (proj (tr.take j)) x.seg = false →
      ∃ k t', i < k ∧ k < j ∧ tr[k]? = some (.wire (.cwndReduced t'))) ∧
  (∀ i t, tr[i]? = some (.timerExpired t) →
    established a (proj (tr.take i)) = true → ectEver (proj (tr.take i)) = true →
    earliestOutstanding a (proj (tr.take i)) ≠ none →
    onlyZeroWindowProbeOutstanding a (proj (tr.take i)) = false →
    ∀ j x m, i < j → tr[j]? = some (.sent x m) →
      x.seg.header.flags.syn = false → newData a (proj (tr.take j)) x.seg = true →
      isProbe a (proj (tr.take j)) x.seg = false →
      ∃ k t', i < k ∧ k < j ∧ tr[k]? = some (.wire (.cwndReduced t'))) ∧
  (∀ i x m pc, tr[i]? = some (.received x m) → x.d.action = .process →
    x.seg.header.flags.ece = true → established a (proj (tr.take i)) = true →
    ecnMayMark (proj (tr.take i)) = true → ectEver (proj (tr.take i)) = true →
    congestionNow (tr.take i) = some pc → pc.cwnd ≤ pc.smss →
    reducedThisWindow a (tr.take i) = false →
    ∀ j s n, i < j → tr[j]? = some (.sent s n) →
      s.seg.header.flags.syn = false → newData a (proj (tr.take j)) s.seg = true →
      isProbe a (proj (tr.take j)) s.seg = false →
      ∃ k t', i < k ∧ k < j ∧ tr[k]? = some (.wire (.cwndReduced t'))) ∧
  (∀ i t, tr[i]? = some (.wire (.cwndReduced t)) →
    ∃ j < i,
      (∀ k, j < k → k < i → ∀ t', tr[k]? ≠ some (.wire (.cwndReduced t'))) ∧
      ((∃ t' c pc, tr[j]? = some (.congestion t' c) ∧ congestionNow (tr.take j) = some pc ∧
          c.cwnd < pc.cwnd ∧ isRecoveryDeflation a (tr.take j) = false) ∨
       (∃ t', tr[j]? = some (.timerExpired t')) ∨
       (∃ t' y, tr[j]? = some (.lossDetected t' y)) ∨
       (∃ x m, tr[j]? = some (.received x m) ∧
          x.d.action = .process ∧ x.seg.header.flags.ece = true ∧
          ecnMayMark (proj (tr.take j)) = true ∧
          reducedThisWindow a (tr.take j) = false)))

/-! ## The application interface -/

/- RFC 9293 §3.6, verbatim:

  A TCP connection may terminate in two ways: (1) the normal TCP close
  sequence using a FIN handshake (Figure 12), and (2) an "abort" in
  which one or more RST segments are sent and the connection state is
  immediately discarded.  If the local TCP connection is closed by the
  remote side due to a FIN or RST received from the remote side, then
  the local application MUST be informed whether it closed normally or
  was aborted (MUST-12).
-/

/- RFC 9293 §3.10.7.4, second check, verbatim:

      -  SYN-RECEIVED STATE

         o  If the RST bit is set,

            +  If this connection was initiated with a passive OPEN
               (i.e., came from the LISTEN state), then return this
               connection to LISTEN state and return.  The user need not
               be informed.  If this connection was initiated with an
               active OPEN (i.e., came from SYN-SENT state), then the
               connection was refused; signal the user "connection
               refused".  In either case, the retransmission queue
               should be flushed.  And in the active OPEN case, enter
               the CLOSED state and delete the TCB, and return.
-/

/-- The report owed for a connection reset by the peer's <RST> after the
protocol log `p`: "connection refused" in SYN-RECEIVED (§3.10.7.4, second
check; a reset there closes the connection only after an active OPEN, a
passive one goes back to LISTEN, `RxAction.toListen`), else an abort
(§3.6, MUST-12). -/
def resetReport (a : Agreed) (p : List Event) : Report :=
  if phase a p = .synReceived then .refused else .aborted

/-- RFC 9293 §3.6: "If the local TCP connection is closed by the remote side
due to a FIN or RST received from the remote side, then the local
application MUST be informed whether it closed normally or was aborted
(MUST-12)." A reset by the peer's <RST> is reported as an abort, or as
"connection refused" in SYN-RECEIVED after an active OPEN (§3.10.7.4,
`resetReport`); the deletion that ends the FIN handshake (LAST-ACK,
TIME-WAIT, at its timeout or its hand-off) as a normal close. The report is part of the response
(`inResponse`): the RFC gives it no place among the rest. -/
def CloseReportOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i, i + 1 < tr.length →
    (∀ x m, tr[i]? = some (.received x m) → x.d.action = .reset →
      ∃ k t, inResponse tr i k = true ∧
        tr[k]? = some (.report t (resetReport a (proj (tr.take i))))) ∧
    (∀ t c, tr[i]? = some (.wire (.closed t c)) →
      (c = .finished ∨ c = .timeWaitDone ∨ c = .handOff) →
      ∃ k t', inResponse tr i k = true ∧ tr[k]? = some (.report t' .closedNormally))

/- RFC 9293 §3.10.8, verbatim:

   USER TIMEOUT

   *  For any state if the user timeout expires, flush all queues,
      signal the user "error: connection aborted due to user timeout" in
      general and for any outstanding calls, delete the TCB, enter the
      CLOSED state, and return.
-/

/-- Whether the configured user timeout has elapsed at time `t` on an
outstanding segment whose zero-window probes are not being answered
(RFC 9293 §3.10.8, §3.8.6.1 MUST-37), measured from `stalledSince` (so
partial-ACK progress resets the user-timeout stall clock). -/
def userTimeoutExpiredAt (a : Agreed) (pre : List (Entry Message)) (t : Nat) : Bool :=
  !probesAnswered a (proj pre) &&
  match userTimeoutNow pre, earliestOutstanding a (proj pre) with
  | some ms, some y =>
    match stalledSince a pre y with
    | some f => decide (f + ms ≤ t)
    | none => false
  | _, _ => false

/-- RFC 9293 §3.10.8 (USER TIMEOUT): once `f + ms ≤ t` at a timer expiry with
an outstanding segment and probes unanswered, the connection MUST abort
immediately in that response (`.wire (.closed _ .timeout)` with no
intervening retransmission) and signal `Report.userTimeout`. Likewise, a
user-timeout deletion `.wire (.closed t .timeout)` signals `Report.userTimeout`
in its response. -/
def UserTimeoutOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  (∀ i t, tr[i]? = some (.timerExpired t) →
    userTimeoutExpiredAt a (tr.take i) t = true →
    (i + 1 < tr.length →
      ∃ k t', inResponse tr i k = true ∧ tr[k]? = some (.wire (.closed t' .timeout)) ∧
        ∀ j, i < j → j < k → ∀ x m, tr[j]? ≠ some (.sent x m)) ∧
    (i + 2 < tr.length →
      ∃ k t', inResponse tr i k = true ∧ tr[k]? = some (.report t' .userTimeout))) ∧
  (∀ i t, tr[i]? = some (.wire (.closed t .timeout)) →
    userTimeoutExpiredAt a (tr.take i) t = true →
    i + 1 < tr.length →
    ∃ k t', tr[k]? = some (.report t' .userTimeout) ∧
      (inResponse tr i k = true ∨
        ∃ j te, j < i ∧ tr[j]? = some (.timerExpired te) ∧
          inResponse tr j i = true ∧ inResponse tr j k = true))

/- RFC 9293 §3.8.5, verbatim:

  The method employs an urgent field that is carried in all segments
  transmitted.  The URG control flag indicates that the urgent field is
  meaningful and must be added to the segment sequence number to yield
  the urgent pointer.  The absence of this flag indicates that there is
  no urgent data outstanding.
-/

/-- The urgent pointer of a received segment with URG (RFC 9293 §3.8.5: the
urgent field "must be added to the segment sequence number to yield the
urgent pointer"). -/
def rxUrgent (r : Rx) : Option UInt32 :=
  if r.seg.header.flags.urg then some (r.seg.header.seq + UInt32.ofNat r.seg.header.urgent.toNat) else none

/- RFC 9293 §3.10.7.4, verbatim:

  o  If the URG bit is set, RCV.UP <- max(RCV.UP,SEG.UP), and
     signal the user that the remote side has urgent data if the
     urgent pointer (RCV.UP) is in advance of the data consumed.
     If the user has already been signaled (or is still in the
     "urgent mode") for this continuous sequence of urgent data,
     do not signal the user again.
-/

/-- The data octets RCV.NXT has advanced over in the log: at each arrival,
the advance of RCV.NXT, less the FIN when this arrival made it contiguous
(RFC 9293 §3.10.7.4 seventh and eighth steps). The peer's SYN is not
counted: the receive state starts just past it. -/
def rcvdData (a : Agreed) (p : List Event) : Nat :=
  ((withPrefix p).map fun pe => match pe.2 with
    | .received r =>
      match receiveState a pe.1, receiveState a (pe.1 ++ [pe.2]) with
      | some b, some c => (c.next - b.next).toNat - (if !b.finDone && c.finDone then 1 else 0)
      | none, some c => (c.next - (r.seg.header.seq + 1)).toNat - (if c.finDone then 1 else 0)
      | _, none => 0
    | _ => 0).sum

/-- Unbounded stream offset (from `IRS + 1`) of a received segment's urgent
pointer relative to the receive window base (`SEG.SEQ + 1` on `<SYN,ACK>` in
`SYN-SENT`, `RCV.NXT` in synchronized states), avoiding 2 GiB wraparound
(RFC 9293 §§3.8.5, 3.10.7.3, 3.10.7.4). -/
def rxUrgentOffset (a : Agreed) (p : List Event) (r : Rx) : Option Nat :=
  match rxUrgent r with
  | none => none
  | some u =>
    let base := if phase a p == .synSent then r.seg.header.seq + 1 else r.d.rcvNxt
    if le32 base u then some (rcvdData a p + (u - base).toNat)
    else some (rcvdData a p - (base - u).toNat)

/-- The receive urgent pointer RCV.UP as an unbounded stream offset after the
log: the furthest urgent offset received on processed segments while in
ESTABLISHED, FIN-WAIT-1, or FIN-WAIT-2 (before peer FIN, ignoring post-FIN
URGs per RFC 9293 §3.10.7.4 Sixth Check). -/
def rcvUpOffset (a : Agreed) (p : List Event) : Option Nat :=
  (withPrefix p).foldl (fun up pe => match pe.2 with
    | .received r =>
      if r.d.action == .process && (phase a (pe.1 ++ [.received r]) == .synchronized) &&
          (peerFinSeq a pe.1).isNone then
        match rxUrgentOffset a pe.1 r, up with
        | some u, none => some u
        | some u, some v => some (max v u)
        | none, _ => up
      else up
    | _ => up) none

/- RFC 9293 §3.10.7.3, verbatim:

  If there are other controls or text in the segment, then continue
  processing at the sixth step under Section 3.10.7.4 where the URG bit
  is checked; otherwise, return.
-/

/- RFC 9293 §3.10.7.4, verbatim:

  Sixth, check the URG bit:

  -  ESTABLISHED STATE

  -  FIN-WAIT-1 STATE

  -  FIN-WAIT-2 STATE

     o  If the URG bit is set, RCV.UP <- max(RCV.UP,SEG.UP), and
        signal the user that the remote side has urgent data if the
        urgent pointer (RCV.UP) is in advance of the data consumed.
        If the user has already been signaled (or is still in the
        "urgent mode") for this continuous sequence of urgent data,
        do not signal the user again.

  -  CLOSE-WAIT STATE

  -  CLOSING STATE

  -  LAST-ACK STATE

  -  TIME-WAIT STATE

     o  This should not occur since a FIN has been received from the
        remote side.  Ignore the URG.
-/

/- RFC 9293 §3.8.5, verbatim:

  A TCP implementation MUST (MUST-32) inform the application layer
  asynchronously whenever it receives an urgent pointer and there was
  previously no pending urgent data, or whenever the urgent pointer
  advances in the data stream.  The TCP implementation MUST (MUST-33)
  provide a way for the application to learn how much urgent data
  remains to be read from the connection, or at least to determine
  whether more urgent data remains to be read [19].
-/

/-- The octets RECEIVE has returned, in the order of the calls. -/
def receivedStream (tr : List (Entry Message)) : Bytes :=
  (tr.filterMap fun e => match e with
    | .user _ (.receive d) => some d
    | _ => none).flatten

/-- RFC 9293 §3.8.5 (MUST-32, MUST-33), §3.10.7.3 Fourth Check, and §3.10.7.4
Sixth Check: on entering or in ESTABLISHED, FIN-WAIT-1, and FIN-WAIT-2 (before
a peer FIN is received), when a processed segment carries an urgent pointer
ahead of the data consumed by RECEIVE (`(receivedStream ...).length`) and
either no urgent data was pending or the urgent pointer advances, the
immediate reaction burst reports `.urgent n` with `n = uOff - consumed`. In
CLOSE-WAIT, CLOSING, LAST-ACK, and TIME-WAIT, URG is ignored. -/
def UrgentReportOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i x m, tr[i]? = some (.received x m) → reactionEnd tr i < tr.length → x.d.action = .process →
    let p := proj (tr.take i)
    phase a (p ++ [.received x]) = .synchronized → (peerFinSeq a p).isNone = true →
    let consumed := (receivedStream (tr.take i)).length
    ∀ uOff, rxUrgentOffset a p x = some uOff → consumed < uOff →
    (match rcvUpOffset a p with
     | none => true
     | some v => decide (v ≤ consumed) || decide (v < uOff)) = true →
    ∃ k t n, i < k ∧ k < reactionEnd tr i ∧ tr[k]? = some (.report t (.urgent n)) ∧
      n = uOff - consumed

/- RFC 9293 §3.10.2, verbatim:

  *  If the URGENT flag is set, then SND.UP <- SND.NXT and set the
     urgent pointer in the outgoing segments.
-/

/- RFC 9293 §3.8.5, verbatim:

  However, TCP implementations MUST still include support for the
  urgent mechanism (MUST-30).
  [...]
  A TCP implementation MUST support a sequence of urgent data of any
  length (MUST-31) [19].
-/

/-- The stream offset at the end of the latest `SEND` call with the `URGENT`
flag set, if any (RFC 9293 §3.10.2). -/
def urgentEndOffset (tr : List (Entry Message)) : Option Nat :=
  (prefixes tr).foldl (fun acc pe => match pe.2 with
    | .user _ (.send d true _) => some (written pe.1 + d.length)
    | _ => acc) none

/-- Unbounded stream offset of a non-SYN, non-RST, non-keep-alive segment's
starting sequence number `seq` relative to `ackedStreamOffset`, safe across
32-bit sequence wraparound (RFC 9293 §3.8.5 MUST-31). -/
def segStreamOffset (a : Agreed) (p : List Event) (seq : UInt32) : Nat :=
  let st := sndState a p
  let synAdj := if st.synAcked then 0 else 1
  let base := st.una + UInt32.ofNat synAdj
  if le32 base seq then ackedStreamOffset a p + (seq - base).toNat
  else ackedStreamOffset a p - (base - seq).toNat

/-- RFC 9293 §3.8.5 (MUST-30, MUST-31), §3.10.2: `Tx.loc.sndUp` tracks the
urgent pointer requested by `UserCall.send _ true _`. Keep-alive probes are
exempt (they carry `SEG.SEQ = SND.NXT - 1` after all data is acknowledged and
must not set `URG`). For non-RST, non-SYN, non-keep-alive segments, `loc.sndUp`
is set whenever urgent data up to unbounded stream offset `off` is not yet
completely acknowledged (`ackedStreamOffset < off`) and still ahead of the
segment's unbounded stream offset (`segStreamOffset < off`): exact
`iss + 1 + off` when `off - segOff < 2^31`, and a clamped in-front `up` with
`65536 ≤ (up - SEG.SEQ).toNat` when the urgent sequence exceeds 2 GiB
(MUST-31, RFC 7323 Appendix A); otherwise `loc.sndUp = none`. -/
def SendUrgentOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x _ =>
      let p := proj pe.1
      let st := sndState a p
      x.seg.header.flags.rst = false → x.seg.header.flags.syn = false →
      keepAliveForm st x.seg = false →
      ∀ iss, st.iss = some iss →
      match urgentEndOffset pe.1 with
      | none => x.loc.sndUp = none
      | some off =>
        let segOff := segStreamOffset a p x.seg.header.seq
        if ackedStreamOffset a p < off ∧ segOff < off then
          if off - segOff < 2 ^ 31 then
            x.loc.sndUp = some (iss + 1 + UInt32.ofNat off)
          else
            ∃ up, x.loc.sndUp = some up ∧ lt32 x.seg.header.seq up = true ∧
              65536 ≤ (up - x.seg.header.seq).toNat
        else x.loc.sndUp = none
    | _ => True

/- RFC 5681 §4.2, verbatim:

  A TCP receiver MUST NOT generate more than one ACK for every incoming
  segment, other than to update the offered window as the receiving
  application consumes new data (see [RFC813] and page 42 of [RFC793]).
-/

/-- RFC 5681 §4.2: a bare ACK relying on the window-update exemption (no
unspent incoming-segment credit remaining in `ackAllowance`) must be backed by
the receiving application consuming new data (`receivedStream` grew since the
previous ACK). -/
def WindowUpdateBackedOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i x m, tr[i]? = some (.sent x m) →
    let p := proj (tr.take i)
    bareAck a p x.seg = true → windowUpdate a p x.seg = true → (ackAllowance a p).1 = 0 →
    ∀ j t n, j < i → tr[j]? = some (.sent t n) →
      t.seg.header.flags.ack = true → t.seg.header.flags.syn = false → t.seg.header.flags.rst = false →
      (∀ k, j < k → k < i → ∀ y o, tr[k]? = some (.sent y o) →
        !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst)) →
      (receivedStream (tr.take j)).length < (receivedStream (tr.take i)).length

/-! ### SEND, RECEIVE, CLOSE and ABORT -/

/- RFC 9293 §3.10.2, verbatim:

     ESTABLISHED STATE

     CLOSE-WAIT STATE

     *  Segmentize the buffer and send it with a piggybacked
        acknowledgment (acknowledgment value = RCV.NXT).  If there is
        insufficient space to remember this buffer, simply return "error:
        insufficient resources".
-/

/-- Which of a segment's new octets the `i`th data octet is: how many octets
before it in the segment were never sent before. -/
def newIndex (a : Agreed) (p : List Event) (s : Segment) (i : Nat) : Nat :=
  ((List.range i).filter fun j => !sentBefore a p (s.firstDataSeq + UInt32.ofNat j)).length

/-- RFC 9293 §3.9.1.2: "This call causes the data contained in the indicated
user buffer to be sent on the indicated connection", and "Multiple SENDs are
served in first come, first served order". Every data octet a segment sends
for the first time is the next octet of what the application gave SEND: the
new octets sent so far are the start of `sendStream`, in order. A
retransmitted octet repeats the octet first sent at its position
(`TcpProtoSpec.SendSequenceOk`). -/
def SendDataOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x _ =>
      let p := proj pe.1
      streamSend a p x.seg = true →
      ∀ i < x.seg.data.length, sentBefore a p (x.seg.firstDataSeq + UInt32.ofNat i) = false →
        (sendStream pe.1)[sentNew a pe.1 + newIndex a p x.seg i]? = some (x.seg.data.getD i 0)
    | _ => True

/- RFC 9293 §3.9.1.4, verbatim:

  Thus, it should be acceptable
  to make several SEND calls, followed by a CLOSE, and expect all the
  data to be sent to the destination.  It should also be clear that
  users should continue to RECEIVE on CLOSING connections since the
  remote peer may be trying to transmit the last of its data.  Thus,
  CLOSE means "I have no more to send" but does not mean "I will not
  receive any more."
-/

/- RFC 9293 §3.10.2, verbatim:

     FIN-WAIT-1 STATE

     FIN-WAIT-2 STATE

     CLOSING STATE

     LAST-ACK STATE

     TIME-WAIT STATE

     *  Return "error: connection closing" and do not service request.
-/

/-- CLOSE means "I have no more to send" (RFC 9293 §3.9.1.4), and a
SEND once the connection is closing is answered "error: connection closing"
(RFC 9293 §3.10.2) and not serviced. No SEND is accepted after the application's CLOSE. -/
def SendAfterCloseOk (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .user _ (.send _ _ _) => pe.1.any Entry.closeCall = false
    | _ => True

/-- An application call that opens the connection. -/
def Entry.openCall : Entry Message → Bool
  | .user _ (.openActive ..) | .user _ (.openPassive ..) => true
  | _ => false

/- RFC 4291 §2.5.2, verbatim:

  The unspecified address must not be used as the destination address
  of IPv6 packets or in IPv6 Routing headers.
-/

/- RFC 9293 §3.9.1.1, verbatim:

  A TCP implementation MUST reject as an error a local OPEN call for an
  invalid remote IP address (e.g., a broadcast or multicast address)
  (MUST-46).
-/

/-- The remote address is a multicast address or the IPv4 limited broadcast
address (as `Network.localGroup` for the local one). -/
def Network.remoteGroup : Network → Bool
  | .ipv4 _ dst =>
    decide ((0xE0000000 ≤ dst.toNat ∧ dst.toNat < 0xF0000000) ∨ dst.toNat = 0xFFFFFFFF)
  | .ipv6 _ dst => decide (dst.toNat / 2 ^ 120 = 0xFF)

/-- The remote address is the unspecified address (`0.0.0.0` or `::`,
RFC 9293 §3.10.1, §3.9.1.1 MUST-46, RFC 4291 §2.5.2). -/
def Network.remoteUnspecified : Network → Bool
  | .ipv4 _ dst => decide (dst.toNat = 0)
  | .ipv6 _ dst => decide (dst.toNat = 0)

/-- The remote address is invalid for an active OPEN: multicast, limited
broadcast, or unspecified (RFC 9293 §3.9.1.1 MUST-46, RFC 4291 §2.5.2). -/
def Network.remoteInvalid (net : Network) : Bool :=
  net.remoteGroup || net.remoteUnspecified

/-- The connection is in LISTEN: the last OPEN was passive, it has not
ended, and it has sent and processed no SYN (`phase` `.start`). Its remote
socket is unspecified: this interface's passive OPEN names no remote
(`UserCall.openPassive`). -/
def listening (tr : List (Entry Message)) : Bool :=
  lastCall tr (fun c => match c with
    | .openPassive _ => some true
    | .openActive .. => some false
    | _ => none) == some true &&
  !ended (proj tr) && (peerSyn (proj tr)).isNone && (ourSyns (proj tr)).isEmpty

/- RFC 9293 §3.10.3, verbatim:

     ESTABLISHED STATE

     FIN-WAIT-1 STATE

     FIN-WAIT-2 STATE

     *  If insufficient incoming segments are queued to satisfy the
        request, queue the request.  If there is no queue space to
        remember the RECEIVE, respond with "error: insufficient
        resources".
     [...]
     CLOSE-WAIT STATE

     *  Since the remote side has already sent FIN, RECEIVEs must be
        satisfied by data already on hand, but not yet delivered to the
        user.  If no text is awaiting delivery, the RECEIVE will get an
        "error: connection closing" response.  Otherwise, any remaining
        data can be used to satisfy the RECEIVE.

     CLOSING STATE

     LAST-ACK STATE

     TIME-WAIT STATE

     *  Return "error: connection closing".
-/

/- RFC 9293 §3.6.1, verbatim:

   However, it MAY accept a new SYN from the remote TCP endpoint to
   reopen the connection directly from TIME-WAIT state (MAY-2), if it:

   (1)  assigns its initial sequence number for the new connection to be
        larger than the largest sequence number it used on the previous
        connection incarnation, and

   (2)  returns to TIME-WAIT state if the SYN turns out to be an old
        duplicate.
-/

/- RFC 6191 §2, verbatim:

      *  If TCP Timestamps would be enabled for the new incarnation of
         the connection, honor the incoming connection request (creating
         a connection in the SYN-RECEIVED state).
-/

/-- Whether a connection is live (has an active TCB or listening record):
either opened by a local `OPEN` call or explicitly marked as reopened directly
into `SYN-RECEIVED` from `TIME-WAIT` (`reopened = true`, RFC 9293 §3.6.1 MAY-2,
RFC 6191 §2), and not yet ended. A fresh log with no `OPEN` is never live. -/
def connectionLive (a : Agreed) (pre : List (Entry Message)) (reopened : Bool := false) : Bool :=
  (pre.any Entry.openCall || (reopened && phase a (proj pre) != .start)) && !ended (proj pre)

/- RFC 9293 §3.10.7.1, verbatim:

   3.10.7.1.  CLOSED STATE

      If the state is CLOSED (i.e., TCB does not exist), then

         all data in the incoming segment is discarded.  An incoming
         segment containing a RST is discarded.  An incoming segment not
         containing a RST causes a RST to be sent in response.
-/

/- RFC 9293 §3.10.1 (OPEN Call, CLOSED STATE), verbatim:

      if active and the remote
      socket is specified, issue a SYN segment.  An initial send
      sequence number (ISS) is selected.  A SYN segment of the form
      <SEQ=ISS><CTL=SYN> is sent.  Set SND.UNA to ISS, SND.NXT to ISS+1,
      enter SYN-SENT state, and return.

   RFC 9293 §3.10.7.3 (SYN-SENT STATE), verbatim:

      -  Otherwise, enter SYN-RECEIVED, form a SYN,ACK segment

            <SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>
-/

/-- Whether the connection was opened actively (the last `OPEN` call was
`openActive`; a passive `OPEN` or `TIME-WAIT` reopen is `false`, RFC 9293
§3.5 MUST-11, §3.10.1). -/
def openedActively (tr : List (Entry Message)) : Bool :=
  lastCall tr (fun c => match c with
    | .openActive .. => some true
    | .openPassive _ => some false
    | _ => none) == some true

/-- The connection is in SYN-SENT before sending its initial `<SYN>`: the last
OPEN was active, it has not ended, and it has sent and processed no SYN
(`phase` `.start`, RFC 9293 §3.10.1). -/
def activeOpening (tr : List (Entry Message)) : Bool :=
  openedActively tr &&
  !ended (proj tr) && (peerSyn (proj tr)).isNone && (ourSyns (proj tr)).isEmpty

/-- RFC 9293 §3.10.7.1 (CLOSED STATE), §3.10.1 / §3.10.7.3 (active OPEN in
SYN-SENT), §3.5 (MUST-11), and §3.6.1 (MAY-2): sending an initial `<SYN>`
requires an active `OPEN` (`openedActively`), processing an incoming `<SYN>` at
`Phase.start` requires an open passive `LISTEN` (`listening`), a direct
`TIME-WAIT` reopen (`reopened = true` after its carried setting calls), or a
live active-OPEN TCB before its initial `<SYN>` is sent (`activeOpening`), and
the processed peer `SYN` records `openedActively` (with `TIME-WAIT` reopen
counted as passive) as the sole source for `passiveOpen`. -/
def SynRequiresOpenOk (a : Agreed) (tr : List (Entry Message)) (reopened : Bool := false) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x _ =>
      x.seg.isInitialSyn = true → openedActively pe.1 = true
    | .received x _ =>
      (phase a (proj pe.1) = .start → x.d.action = .process →
        listening pe.1 = true ∨ (reopened = true ∧ pe.1.all Entry.setting = true) ∨
        activeOpening pe.1 = true) ∧
      ((peerSyn (proj pe.1)).isNone = true → x.seg.isSyn = true → x.d.action = .process →
        x.d.activeOpen = openedActively pe.1 ∧ x.d.reopen = (reopened && pe.1.all Entry.setting))
    | _ => True

/- RFC 9293 §3.10.1 (LISTEN STATE), verbatim:

      If there is no room to queue the request, respond with "error:
      insufficient resources".
-/

/-- RFC 9293 §3.10: when TCP may answer the application's call with an
error and not service it, by the RFC's text for each call.

* "insufficient resources": an OPEN with no room for a new connection
  (§3.10.1, CLOSED STATE: not while the connection is open; and active OPEN in
  LISTEN STATE when there is no room to queue the request), a SEND with no
  space to queue or remember its buffer, in SYN-SENT, SYN-RECEIVED,
  ESTABLISHED or CLOSE-WAIT (§3.10.2), a RECEIVE with no queue space to
  remember it, in LISTEN, SYN-SENT, SYN-RECEIVED, ESTABLISHED, FIN-WAIT-1,
  or FIN-WAIT-2 (§3.10.3: before the peer's FIN).
* "connection closing": a SEND once the application has called CLOSE
  (§3.10.2 in FIN-WAIT-1, FIN-WAIT-2, CLOSING, LAST-ACK and TIME-WAIT, and
  `SendAfterCloseOk`), a second CLOSE (§3.10.4), and a RECEIVE after the
  peer's FIN when either all received data has been delivered (drained
  CLOSE-WAIT) or the local side has also closed (CLOSING, LAST-ACK,
  TIME-WAIT; §3.10.3).
* "connection does not exist": any call but OPEN before the connection
  was opened or after it ended (§§3.10.2 to 3.10.6, CLOSED STATE).
* "connection already exists": an OPEN while the connection is open, in
  any state but CLOSED and LISTEN (§3.10.1, SYN-SENT to TIME-WAIT).
* "remote socket unspecified": in LISTEN, whose remote socket a passive
  OPEN leaves unspecified (`listening`), a SEND (§3.10.2) or passive OPEN
  (§3.10.1), or an active OPEN to an unspecified remote address (`0.0.0.0`
  or `::`, §3.10.1).
* The rejection of MUST-46 (§3.9.1.1): an active OPEN for an invalid remote
  IP address: a broadcast address (the call's `remoteBroadcast`), or a
  multicast, limited broadcast, or unspecified address
  (`Network.remoteInvalid`). -/
/- RFC 9293 §3.10.4, verbatim:

   CLOSE-WAIT STATE

   *  Queue this request until all preceding SENDs have been
      segmentized; then send a FIN segment, enter LAST-ACK state.
-/

/- RFC 9293 §3.6, verbatim:

   CLOSE is an operation meaning "I have no more data to send."  The
   notion of closing a full-duplex connection is subject to ambiguous
   interpretation, of course, since it may not be obvious how to treat
   the receiving side of the connection.  We have chosen to treat CLOSE
   in a simplex fashion.  The user who CLOSEs may continue to RECEIVE
   until the TCP receiver is told that the remote peer has CLOSED also.
   Thus, a program could initiate several SENDs followed by a CLOSE, and
   then continue to RECEIVE until signaled that a RECEIVE failed because
   the remote peer has CLOSED.
-/

def RefusedOk (net : Network) (a : Agreed) (tr : List (Entry Message)) (reopened : Bool := false) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .refused _ c e =>
      let live := connectionLive a pe.1 reopened = true
      let closeCalled := pe.1.any Entry.closeCall = true
      match e, c with
      | .insufficientResources, .openActive .. => ¬ live ∨ listening pe.1 = true
      | .insufficientResources, .openPassive .. => ¬ live
      | .insufficientResources, .send .. => live ∧ ¬ closeCalled ∧ listening pe.1 = false
      | .insufficientResources, .receive .. => live ∧ (peerFinSeq a (proj pe.1)).isNone = true
      | .connectionClosing, .send .. | .connectionClosing, .close => live ∧ closeCalled
      | .connectionClosing, .receive .. =>
        live ∧ (peerFinSeq a (proj pe.1)).isSome = true ∧
        (receivedStream pe.1).length = rcvdData a (proj pe.1)
      | .connectionDoesNotExist, .openActive .. | .connectionDoesNotExist, .openPassive .. => False
      | .connectionDoesNotExist, _ => ¬ live
      | .connectionAlreadyExists, .openActive .. => live ∧ listening pe.1 = false
      | .connectionAlreadyExists, .openPassive .. => live ∧ listening pe.1 = false
      | .remoteSocketUnspecified, .send .. | .remoteSocketUnspecified, .openPassive .. =>
        listening pe.1 = true
      | .remoteSocketUnspecified, .openActive .. => net.remoteUnspecified = true
      | .invalidRemote, .openActive _ b _ => b = true ∨ net.remoteInvalid = true
      | _, _ => False
    | _ => True

/- RFC 9293 §3.10.1, verbatim:

   ESTABLISHED STATE

   FIN-WAIT-1 STATE

   FIN-WAIT-2 STATE

   CLOSE-WAIT STATE

   CLOSING STATE

   LAST-ACK STATE

   TIME-WAIT STATE

   *  Return "error: connection already exists".
-/

/- RFC 9293 §3.10.2, verbatim:

   CLOSED STATE (i.e., TCB does not exist)

   *  If the user does not have access to such a connection, then return
      "error: connection illegal for this process".

   *  Otherwise, return "error: connection does not exist".
-/

/- RFC 9293 §3.10.3, verbatim:

   *  Since the remote side has already sent FIN, RECEIVEs must be
      satisfied by data already on hand, but not yet delivered to the
      user.  If no text is awaiting delivery, the RECEIVE will get an
      "error: connection closing" response.  Otherwise, any remaining
      data can be used to satisfy the RECEIVE.
-/

/- RFC 9293 §3.10.4, verbatim:

   CLOSING STATE

   LAST-ACK STATE

   TIME-WAIT STATE

   *  Respond with "error: connection closing".
-/

/-- RFC 9293 §§3.10.1–3.10.6: accepted `.user` calls must occur only in states
where the RFC permits servicing them rather than returning an error (OPEN on a
non-live connection, or active OPEN on LISTEN; SEND only while live, before
CLOSE, and not in LISTEN; RECEIVE only while live, and after peer FIN only in
CLOSE-WAIT while unread data remains; CLOSE only while live and not in
CLOSING/LAST-ACK/TIME-WAIT; ABORT/STATUS only while live). -/
def UserCallsStateOk (a : Agreed) (tr : List (Entry Message)) (reopened : Bool := false) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .user _ c =>
      let live := connectionLive a pe.1 reopened = true
      let closeCalled := pe.1.any Entry.closeCall = true
      match c with
      | .openActive .. => ¬ live ∨ listening pe.1 = true
      | .openPassive .. => ¬ live
      | .send .. => live ∧ ¬ closeCalled ∧ listening pe.1 = false
      | .receive _ =>
        live ∧ ((peerFinSeq a (proj pe.1)).isNone = true ∨
          (receivedStream pe.1).length < rcvdData a (proj pe.1))
      | .close => live ∧ ¬ (closeCalled ∧ (peerFinSeq a (proj pe.1)).isSome = true)
      | .abort | .status => live
      | _ => True
    | _ => True

/- RFC 9293 §3.10.4, verbatim:

     SYN-RECEIVED STATE

     *  If no SENDs have been issued and there is no pending data to send,
        then form a FIN segment and send it, and enter FIN-WAIT-1 state;
        otherwise, queue for processing after entering ESTABLISHED state.

     ESTABLISHED STATE

     *  Queue this until all preceding SENDs have been segmentized, then
        form a FIN segment and send it.  In any case, enter FIN-WAIT-1
        state.

     FIN-WAIT-1 STATE

     FIN-WAIT-2 STATE

     *  Strictly speaking, this is an error and should receive an "error:
        connection closing" response.  An "ok" response would be
        acceptable, too, as long as a second FIN is not emitted (the first
        FIN may be retransmitted, though).

     CLOSE-WAIT STATE

     *  Queue this request until all preceding SENDs have been
        segmentized; then send a FIN segment, enter LAST-ACK state.
-/

/-- RFC 9293 §3.10.4: the FIN is formed for the application's CLOSE, "until
all preceding SENDs have been segmentized, then form a FIN segment and send
it". A FIN this side sends comes after a CLOSE, and with it every octet the
application gave SEND has been sent. -/
def FinAfterCloseOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x _ =>
      x.seg.header.flags.fin = true → x.seg.header.flags.rst = false →
        pe.1.any Entry.closeCall = true ∧
        sentNew a pe.1 + newOctets a (proj pe.1) x.seg = written pe.1
    | _ => True

/- RFC 9293 §3.10.4, verbatim:

   LISTEN STATE

   *  Any outstanding RECEIVEs are returned with "error: closing"
      responses.  Delete TCB, enter CLOSED state, and return.

   SYN-SENT STATE

   *  Delete the TCB and return "error: closing" responses to any queued
      SENDs, or RECEIVEs.
-/

/-- RFC 9293 §3.10.4: a CLOSE in LISTEN ("Delete TCB, enter CLOSED state,
and return") or SYN-SENT ("Delete the TCB and return "error: closing"
responses to any queued SENDs"), the phases before this side processed a
SYN (`phase` `.start` or `.synSent`), deletes the connection: the response
to the CLOSE (`inResponse`) holds the deletion (`CloseCause.userClose`),
and when octets the application gave SEND are still queued, a report that
answers them "error: closing". A deletion for the user's CLOSE is in the
response to a CLOSE of an open connection. (A RECEIVE here returns octets
read in place, so no RECEIVE is outstanding to answer.) -/
def CloseCallOk (a : Agreed) (tr : List (Entry Message)) (reopened : Bool := false) : Prop :=
  (∀ i t, tr[i]? = some (.wire (.closed t .userClose)) →
    ∃ j t', i = j + 1 ∧ tr[j]? = some (.user t' .close) ∧ connectionLive a (tr.take j) reopened = true) ∧
  (∀ i t, tr[i]? = some (.user t .close) →
    connectionLive a (tr.take i) reopened = true →
    (phase a (proj (tr.take i)) = .start ∨ phase a (proj (tr.take i)) = .synSent) →
    (i + 1 < tr.length → ∃ k t', inResponse tr i k = true ∧ tr[k]? = some (.wire (.closed t' .userClose))) ∧
    (0 < queued a (tr.take i) → i + 2 < tr.length →
      ∃ k t', inResponse tr i k = true ∧ tr[k]? = some (.report t' .closing)))

/- RFC 9293 §3.9.1.6, verbatim:

  This command causes all pending SENDs and RECEIVES to be aborted, the
  TCB to be removed, and a special RST message to be sent to the remote
  TCP peer of the connection.
-/

/-- The application's ABORT call, or resource management's request that the
connection be aborted (`Entry.reclaimed`), which TCP carries out as an
ABORT (RFC 6429 §1: "The TCP implementation needs to, of course, comply by
aborting such connections"). -/
def Entry.abortCall : Entry Message → Bool
  | .user _ .abort => true
  | .reclaimed _ => true
  | _ => false

/-- RFC 9293 §3.10.5 (quoted at `TcpProtoSpec.abortMayRst`): on ABORT, in
SYN-RECEIVED, ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2 and CLOSE-WAIT "Send a
reset segment: <SEQ=SND.NXT><CTL=RST>", "all segments queued for
transmission (except for the RST formed above) or retransmission should be
flushed. Delete the TCB, enter CLOSED state, and return"; in the other
states delete the TCB. After the application's ABORT, this side sends
nothing but that reset (whose form `TcpProtoSpec.SendRules` fixes, and
which `TcpProtoSpec.CloseOk` requires in those states), takes no more
segments, and the deletion is the abort's. -/
def AbortCallOk (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, pe.1.any Entry.abortCall = true → match pe.2 with
    | .sent x _ => x.seg.header.flags.rst = true
    | .received _ _ => False
    | .wire (.closed _ c) => c = .abort
    | _ => True

/- RFC 9293 §3.10.3, verbatim:

     ESTABLISHED STATE

     FIN-WAIT-1 STATE

     FIN-WAIT-2 STATE

     *  If insufficient incoming segments are queued to satisfy the
        request, queue the request.  If there is no queue space to
        remember the RECEIVE, respond with "error: insufficient
        resources".

     *  Reassemble queued incoming segments into receive buffer and return
        to user.  Mark "push seen" (PUSH) if this is the case.
-/

/- RFC 9293 §3.10.7.4, verbatim:

     o  Once the TCP endpoint takes responsibility for the data, it
        advances RCV.NXT over the data accepted, and adjusts RCV.WND
        as appropriate to the current buffer availability.  The
        total of RCV.NXT and RCV.WND should not be reduced.
-/

/- RFC 9293 §3.10.7.4, verbatim:

     o  Segments are processed in sequence.  Initial tests on
        arrival are used to discard old duplicates, but further
        processing is done in SEG.SEQ order.  If a segment's
        contents straddle the boundary between old and new, only the
        new parts are processed.
-/

/-- Stream-offset receive byte table: maps each accepted stream offset
(0-based from `IRS + 1`, unbounded `Nat` across 4 GiB sequence wraparound)
to the bytes legitimately accepted at that offset from `receivePositions` of
taken segments, excluding trimmed out-of-window overlap bytes and bytes
already consumed below `old.next` (RFC 9293 §3.10.7.4 First and Seventh
Checks). -/
def acceptedBytes (a : Agreed) (p : List Event) : List (Nat × UInt8) :=
  ((withPrefix p).foldl (fun (acc : Nat × List (Nat × UInt8)) pe =>
    match pe.2 with
    | .received r =>
      let base := acc.1
      let stBefore := receiveState a pe.1
      let stAfter := receiveState a (pe.1 ++ [pe.2])
      let adv := match stBefore, stAfter with
        | some b, some c => (c.next - b.next).toNat - (if !b.finDone && c.finDone then 1 else 0)
        | none, some c => (c.next - (r.seg.header.seq + 1)).toNat - (if c.finDone then 1 else 0)
        | _, none => 0
      let added :=
        if !r.taken then []
        else
          let oldNext := match stBefore with
            | some b => b.next
            | none => r.seg.header.seq + 1
          let finDone := match stBefore with
            | some b => b.finDone
            | none => false
          if finDone then []
          else
            let pos := receivePositions a pe.1 r
            let finBound := match stAfter.bind (·.fin) with
              | some f => some f
              | none => stBefore.bind (·.fin)
            (List.range r.seg.data.length).filterMap fun j =>
              let y := r.seg.firstDataSeq + UInt32.ofNat j
              if pos.contains y && le32 oldNext y &&
                  (match finBound with | none => true | some f => lt32 y f) then
                some (base + (y - oldNext).toNat, r.seg.data.getD j 0)
              else none
      (base + adv, acc.2 ++ added)
    | _ => acc) (0, [])).2

/- RFC 9293 §3.10, verbatim:

  A natural way to think about processing incoming segments is to
  imagine that they are first tested for proper sequence number (i.e.,
  that their contents lie in the range of the expected "receive window"
  in the sequence number space) and then that they are generally queued
  and processed in sequence number order.

  When a segment overlaps other already received segments, we
  reconstruct the segment to contain just the new data and adjust the
  header fields to be consistent.
-/

/- RFC 9293 §3.10.7.4, verbatim:

  o  Segments are processed in sequence.  Initial tests on
     arrival are used to discard old duplicates, but further
     processing is done in SEG.SEQ order.  If a segment's
     contents straddle the boundary between old and new, only the
     new parts are processed.
-/

/- RFC 2018 §8, verbatim:

  Note that the data receiver is permitted to discard data in its queue
  that has not been acknowledged to the data sender, even if the data
  has already been reported in a SACK option.  Such discarding of
  SACKed packets is discouraged, but may be used if the receiver runs
  out of buffer space.
-/

/-- The octet a segment carries at the sequence number `y`, if `y` is one
of its data octets. -/
def octetAt (s : Segment) (y : UInt32) : Option UInt8 :=
  s.data[(y - s.firstDataSeq).toNat]?

/-- The receiver's octets: those it holds above RCV.NXT, by sequence
number, and the stream RCV.NXT has advanced over, one entry per data
octet. -/
structure RecvOctets where
  held : List (UInt32 × UInt8)
  stream : List (Option UInt8)

/-- One event of the log updates the receiver's octets, following
`receiveStep`.

* A segment taken brings in the octets at its positions in the window
  (`receivePositions`) that are new: not yet passed by RCV.NXT and not
  already held. RFC 9293 §3.10: "When a segment overlaps other already
  received segments, we reconstruct the segment to contain just the new
  data"; §3.10.7.4: "If a segment's contents straddle the boundary between
  old and new, only the new parts are processed."
* RCV.NXT then advances (`receiveState`): the stream takes the octet held at
  each position it passes, except the FIN's.
* Only the positions still queued stay held (`ReceiveState.queued`, which
  the arrival's `queued` and a send's `held` set): a position discarded
  (RFC 2018 §8) is new again when a segment brings it once more. -/
def recvOctetStep (a : Agreed) (o : RecvOctets) (pe : List Event × Event) : RecvOctets :=
  match pe.2 with
  | .received r =>
    match receiveState a (pe.1 ++ [pe.2]) with
    | none => o
    | some c =>
      let old := (receiveState a pe.1).getD
        { next := r.seg.header.seq + 1, queued := [], fin := none, finDone := false }
      let fresh := if r.taken && !old.finDone then
          (receivePositions a pe.1 r).filterMap fun y =>
            if le32 old.next y && !old.queued.contains y then (octetAt r.seg y).map (y, ·) else none
        else []
      let held := o.held ++ fresh
      let got := (List.range (c.next - old.next).toNat).filterMap fun k =>
        let y := old.next + UInt32.ofNat k
        if c.fin == some y then none else some (held.lookup y)
      ⟨held.filter (fun h => c.queued.contains h.1), o.stream ++ got⟩
  | .sent _ =>
    match receiveState a (pe.1 ++ [pe.2]) with
    | none => o
    | some c => { o with held := o.held.filter (fun h => c.queued.contains h.1) }
  | _ => o

/-- The receiver's octets after the log `p`. -/
def recvOctets (a : Agreed) (p : List Event) : RecvOctets :=
  (withPrefix p).foldl (recvOctetStep a) ⟨[], []⟩

/-- The peer's data in sequence order, from the octet after its SYN, as far
as RCV.NXT has advanced: at each sequence number the octet the receiver
took there while it was new. -/
def peerOctets (a : Agreed) (p : List Event) : List (Option UInt8) := (recvOctets a p).stream

/-- RFC 9293 §3.10.3: RECEIVE returns the incoming segments reassembled,
"Reassemble queued incoming segments into receive buffer and return to
user", and the receiver takes responsibility for data as RCV.NXT advances
over it (§3.10.7.4). What RECEIVE returns is the peer's data in sequence
order, from the octet after the peer's SYN (`peerOctets`): never more than
RCV.NXT has advanced over, and each octet the one the receiver took at that
sequence number while it was new, not one a later segment carried there
(§3.10: "we reconstruct the segment to contain just the new data"); and
each octet is one legitimately accepted at that exact unbounded stream
offset (`acceptedBytes`: never a trimmed overlap byte or a 4 GiB stale
byte). -/
def ReceiveDataOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .user _ (.receive d) =>
      let p := proj pe.1
      let before := (receivedStream pe.1).length
      before + d.length ≤ rcvdData a p ∧
      ∀ i < d.length, (peerOctets a p)[before + i]? = some (some (d.getD i 0)) ∧
        (before + i, d.getD i 0) ∈ acceptedBytes a p
    | _ => True

/- RFC 9293 §3.1, verbatim:

     TCP implementations MUST be prepared to handle
     an illegal option length (e.g., zero); a suggested procedure is to
     reset the connection and log the error cause (MUST-7).
-/

/- RFC 9293 §3.6, verbatim:

   A host MAY implement a "half-duplex" TCP close sequence, so that an
   application that has called CLOSE cannot continue to read data from
   the connection (MAY-1).  If such a host issues a CLOSE call while
   received data is still pending in the TCP connection, or if new data
   is received after CLOSE is called, its TCP implementation SHOULD send
   a RST to show that data was lost (SHLD-3).
-/

/- RFC 9293 §3.9.2.2, verbatim:

   Hard Errors
     For ICMP these include Destination Unreachable -- codes 2-4.

     These are hard error conditions, so TCP implementations SHOULD
     abort the connection (SHLD-26).
-/

/- RFC 9293 §3.8.6.1, verbatim:

   A TCP implementation MAY keep its offered receive window closed
   indefinitely (MAY-8).  As long as the receiving TCP peer continues to
   send acknowledgments in response to the probe segments, the sending
   TCP peer MUST allow the connection to stay open (MUST-37).  This
   enables TCP to function in scenarios such as the "printer ran out of
   paper" situation described in Section 4.2.2.17 of [19].  The behavior
   is subject to the implementation's resource management concerns, as
   noted in [41].

   RFC 9293 §5 (Changes from RFC 793), verbatim:

   A note based on RFC 6429 was added to explicitly clarify that system
   resource management concerns allow connection resources to be
   reclaimed.  RFC 6429 is obsoleted in the sense that the clarification
   it describes has been reflected within this base TCP specification.

   RFC 6429 §1 ([41]), verbatim:

   This guidance is not intended to preclude resource management by the
   operating system or application, which may request that connections
   be aborted regardless of whether or not they are in the persist
   condition.  The TCP implementation needs to, of course, comply by
   aborting such connections.

   RFC 6429 §4, verbatim:

   As stated in [RFC1122], a TCP implementation MUST NOT close a
   connection merely because it seems to be stuck in the ZWP or persist
   condition.  Though unstated in RFC 1122, but implicit for system
   robustness, a TCP implementation needs to allow connections in the
   ZWP or persist condition to be closed or aborted by their
   applications or other resource management routines in the operating
   system.
-/

/-- The segment `x`, received after `p`, is a cause for an abort in response
to it by the named rule of `noSendRoom` (RFC 9293 §3.7.1): in SYN-SENT, a
<SYN,ACK> without RST whose ACK satisfies `SND.UNA < SEG.ACK =< SND.NXT`
(RFC 9293 §3.10.7.3, `ActionOk`), that leaves no room for data at MMS_S now
(the path limit of the connection's IP version, as in `ActionOk`;
Timestamps counted when this side's SYN and `x` both carry them), and that
was answered with a reset. -/
def synSentNoRoomAbort (net : Network) (cfg : LocalConfig) (a : Agreed) (p : List Event)
    (x : Rx) : Prop :=
  let f := x.seg.header.flags
  let st := sndState a p
  phase a p = .synSent ∧ f.syn = true ∧ f.ack = true ∧ f.rst = false ∧
    le32 x.seg.header.ack (st.iss.getD 0) = false ∧ lt32 st.nxt x.seg.header.ack = false ∧
    noSendRoom (pathLimit (cfg.pathVersion net.version) p) (tsUsedWith (ourTsOffered p) x.seg) x.seg =
      true ∧ x.d.action = .replyRst

instance (net : Network) (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx) :
    Decidable (synSentNoRoomAbort net cfg a p x) := by
  unfold synSentNoRoomAbort
  infer_instance

/-- The connection is deleted for an abort (`CloseCause.abort`) only for one
of the reasons the RFC gives, as `TimeoutCloseOk` is for a timeout.

* The application's ABORT (§3.10.5).
* Octets for this connection with an illegal option length, for which TCP
  reset the connection (MUST-7: "a suggested procedure is to reset the
  connection"): their outcome is `RxOutcome.reset`, and their ports are the
  connection's, reversed in the segments this side sent.
* An ICMP hard error (§3.9.2.2: "TCP implementations SHOULD abort the
  connection (SHLD-26)").
* A half-duplex close that loses data (§3.6, SHLD-3: "If such a host issues
  a CLOSE call while received data is still pending in the TCP connection,
  or if new data is received after CLOSE is called, its TCP implementation
  SHOULD send a RST"): after a CLOSE, the peer's data taken by the deletion
  is more than RECEIVE had returned before the CLOSE.
* Resource management's request that the connection be aborted
  (`Entry.reclaimed`): "system resource management concerns allow
  connection resources to be reclaimed" (RFC 9293 §5); "The behavior is
  subject to the implementation's resource management concerns" (RFC 9293
  §3.8.6.1); resource management "may request that
  connections be aborted ... The TCP implementation needs to, of course,
  comply by aborting such connections" (RFC 6429 §1; and RFC 9293 §5 notes RFC 6429). The request is carried out as an
  ABORT (`AbortCallOk`, `CallsCarriedOutInRun`, `EndpointFinished`).
* The effective send MSS is zero (a named rule, not an RFC 9293 one; see
  `noSendRoom`): the abort is in response to (`inResponse`) a <SYN,ACK>
  that arrived in SYN-SENT with an acceptable ACK, whose MSS option leaves
  no room for data past TCPhdrsize, and that was answered with a reset
  (`synSentNoRoomAbort`). RFC 9293 §3.7.1: "The maximum
  size of a segment that a TCP endpoint really sends, the "effective send
  MSS", MUST be the smaller (MUST-16) of the send MSS ... and the largest
  transmission size permitted by the IP layer", Eff.snd.MSS =
  min(SendMSS+20, MMS_S) - TCPhdrsize - IPoptionsize; with Eff.snd.MSS
  zero the connection could never send data. A segment whose ACK is not
  acceptable is no cause: RFC 9293 §3.10.7.3, "If the ACK bit is set ... If
  SEG.ACK =< ISS or SEG.ACK > SND.NXT, send a reset (unless the RST bit is
  set, if so drop the segment and return) ... and discard the segment.
  Return.", the connection staying in SYN-SENT; nor is a <SYN> without ACK,
  `which a reset answers with the connection left in SYN-SENT.` When
  `keepAliveAbortCfg = some cfg` (default `none`), an abort deletion is also
  permitted in response to an independent keep-alive timer expiry
  (`keepAliveExpired te`) with pre-input no outstanding data, keep-alives enabled,
  no user timeout in force (`userTimeoutNow = none`), at least two unanswered
  keep-alive probes, at least one RTO elapsed since the last unanswered probe
  (`(tk : Rat) + rto ≤ te`), and an active `<SEQ=SND.NXT><CTL=RST>` sent in the
  same response before `.closed`. -/
def AbortCloseOk (net : Network) (lcfg : LocalConfig) (a : Agreed) (tr : List (Entry Message))
    (keepAliveAbortCfg : Option EndpointConfig := none) : Prop :=
  ∀ i (t : Nat), tr[i]? = some (.wire (.closed t .abort)) →
    (∃ j < i, ∃ t', tr[j]? = some (.user t' .abort)) ∨
    (∃ j < i, ∃ t' bs e, tr[j]? = some (.optionReset t' bs e) ∧ Received net bs (.reset e) ∧
      (∀ x ∈ txs (proj tr), x.seg.header.srcPort = (parseHeader bs).dstPort ∧
        x.seg.header.dstPort = (parseHeader bs).srcPort) ∧
      (∀ r ∈ rxs (proj tr), r.seg.header.srcPort = (parseHeader bs).srcPort ∧
        r.seg.header.dstPort = (parseHeader bs).dstPort)) ∨
    (∃ j < i, ∃ t' e, tr[j]? = some (.icmp t' e) ∧ e.hard = true ∧
      e.seqInFlight a (proj (tr.take j)) = true) ∨
    (∃ j < i, ∃ t', tr[j]? = some (.user t' .close) ∧
      (receivedStream (tr.take j)).length < rcvdData a (proj (tr.take i))) ∨
    (∃ j < i, ∃ t', tr[j]? = some (.reclaimed t')) ∨
    (∃ j, inResponse tr j i = true ∧ ∃ x m, tr[j]? = some (.received x m) ∧
      synSentNoRoomAbort net lcfg a (proj (tr.take j)) x) ∨
    (∃ cfg, keepAliveAbortCfg = some cfg ∧
      ∃ j te, inResponse tr j i = true ∧ tr[j]? = some (.keepAliveExpired te) ∧
        let q := tr.take j
        let p := proj q
        earliestOutstanding a p = none ∧
        (keepAliveNow cfg q).1 = true ∧
        userTimeoutNow q = none ∧
        2 ≤ keepAlivesUnanswered a p ∧
        (∀ tk, lastKeepAliveTime a p = some tk →
          (tk : Rat) + (rtoAfter cfg.rto a q).rto ≤ (te : Rat)) ∧
        ∃ k x m, j < k ∧ k < i ∧ inResponse tr j k = true ∧ tr[k]? = some (.sent x m) ∧
          x.seg.header.flags.rst = true ∧ x.seg.header.flags.ack = false ∧
          x.seg.header.flags.syn = false ∧ x.seg.header.flags.fin = false ∧
          x.seg.header.seq = (sndState a (proj (tr.take k))).nxt)

/- RFC 9293 §3.9.1.1, verbatim:

  A TCP implementation MUST reject as an error a local OPEN call for an
  invalid remote IP address (e.g., a broadcast or multicast address)
  (MUST-46).
-/

def Network.localAddress : Network → AddressesRoutes.Address
  | .ipv4 src _ => .v4 src
  | .ipv6 src _ => .v6 src

/- RFC 9293 §3.9.1.1, verbatim:

  The optional "local IP address" parameter MUST be supported to allow
  the specification of the local IP address (MUST-43).  This enables
  applications that need to select the local IP address used when
  multihoming is present.

  A passive OPEN call with a specified "local IP address" parameter
  will await an incoming connection request to that address.  If the
  parameter is unspecified, a passive OPEN will await an incoming
  connection request to any local IP address and then bind the local IP
  address of the connection to the particular address that is used.

  For an active OPEN call, a specified "local IP address" parameter
  will be used for opening the connection.  If the parameter is
  unspecified, the host will choose an appropriate local IP address
  (see RFC 1122, Section 3.3.4.2).

  If an application on a multihomed host does not specify the local IP
  address when actively opening a TCP connection, then the TCP
  implementation MUST ask the IP layer to select a local IP address
  before sending the (first) SYN (MUST-44).  See the function
  GET_SRCADDR() in Section 3.4 of RFC 1122.

  At all other times, a previous segment has either been sent or
  received on this connection, and TCP implementations MUST use the
  same local address that was used in those previous segments (MUST-
  45).

  A TCP implementation MUST reject as an error a local OPEN call for an
  invalid remote IP address (e.g., a broadcast or multicast address)
  (MUST-46).
-/

/-- OPEN (RFC 9293 §3.9.1.1).

* "The optional "local IP address" parameter MUST be supported to allow the
  specification of the local IP address (MUST-43)"; "For an active OPEN
  call, a specified "local IP address" parameter will be used for opening
  the connection"; "A passive OPEN call with a specified "local IP address"
  parameter will await an incoming connection request to that address."
* "If an application on a multihomed host does not specify the local IP
  address when actively opening a TCP connection, then the TCP
  implementation MUST ask the IP layer to select a local IP address before
  sending the (first) SYN (MUST-44)."
* "A TCP implementation MUST reject as an error a local OPEN call for an
  invalid remote IP address (e.g., a broadcast or multicast address)
  (MUST-46)": such an OPEN is never carried out, so it is not a `user`
  entry; it is answered with an error and not serviced (a `refused` entry,
  `RefusedOk`), and no initial <SYN> is sent for it: one that goes out
  after it is for an active OPEN that was carried out. -/
def OpenOk (net : Network) (tr : List (Entry Message)) : Prop :=
  (∀ (i : Nat) (t : Nat) (c : UserCall), tr[i]? = some (Entry.user t c) →
    (∀ l, ((∃ b r, c = .openActive (some l) b r) ∨ c = .openPassive (some l)) →
      net.localAddress = l ∧
      (∀ x m, Entry.sent x m ∈ tr → m.localAddress = l) ∧
      (∀ x m, Entry.received x m ∈ tr → m.localAddress = l)) ∧
    (∀ b r, c = .openActive none b r → b = false → net.remoteInvalid = false →
      ∀ (j : Nat) (x : Tx) (m : SendMore), i < j → tr[j]? = some (Entry.sent x m) →
        x.seg.header.flags.syn = true →
        (∀ (k : Nat), i < k → k < j → ∀ (y : Tx) (n : SendMore), tr[k]? = some (Entry.sent y n) →
          y.seg.header.flags.syn = false) →
        ∃ (k : Nat) (s : Nat) (addr : AddressesRoutes.Address),
          i < k ∧ k < j ∧ tr[k]? = some (Entry.sourceSelected s addr) ∧
          ∀ (n : SendMore), tr[j]? = some (Entry.sent x n) → n.localAddress = addr) ∧
    (∀ l b r, c = .openActive l b r → b = false ∧ net.remoteInvalid = false)) ∧
  (∀ (i : Nat) (t : Nat) (c : UserCall) (e : CallError), tr[i]? = some (Entry.refused t c e) →
    ∀ l b r, c = .openActive l b r → (b = true ∨ net.remoteInvalid = true) →
    ∀ (j : Nat) (x : Tx) (m : SendMore), i < j → tr[j]? = some (Entry.sent x m) →
      x.seg.isInitialSyn = true →
      ∃ (k : Nat) (t' : Nat) (l' : Option AddressesRoutes.Address) (b' : Bool) (r' : Option (List Nat)),
        k < j ∧ tr[k]? = some (Entry.user t' (.openActive l' b' r')))

/- RFC 9293 §3.9.1.2, verbatim:

  A TCP endpoint MAY implement PUSH flags on SEND calls (MAY-15).  If
  PUSH flags are not implemented, then the sending TCP peer: (1) MUST
  NOT buffer data indefinitely (MUST-60), and (2) MUST set the PSH bit
  in the last buffered segment (i.e., when there is no more queued data
  to be sent) (MUST-61).  The remaining description below assumes the
  PUSH flag is supported on SEND calls.
-/

/-- RFC 9293 §3.9.1.2: "If PUSH flags are not implemented, then the sending
TCP peer: ... (2) MUST set the PSH bit in the last buffered segment (i.e.,
when there is no more queued data to be sent) (MUST-61)." -/
def PushOk (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  cfg.pushFlags = false →
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x _ =>
      0 < newOctets a (proj pe.1) x.seg → queued a (pe.1 ++ [pe.2]) = 0 →
        x.seg.header.flags.psh = true
    | _ => True

/- RFC 9293 §3.9.2.2, verbatim:

  TCP implementations MUST act on an ICMP error message passed up from
  the IP layer, directing it to the connection that created the error
  (MUST-54).  The necessary demultiplexing information can be found in
  the IP header contained within the ICMP message.

  This applies to ICMPv6 in addition to IPv4 ICMP.

  [35] contains discussion of specific ICMP and ICMPv6 messages
  classified as either "soft" or "hard" errors that may bear different
  responses.  Treatment for classes of ICMP messages is described
  below:

  Source Quench
    TCP implementations MUST silently discard any received ICMP Source
    Quench messages (MUST-55).  See [11] for discussion.

  Soft Errors
    For IPv4 ICMP, these include: Destination Unreachable -- codes 0,
    1, 5; Time Exceeded -- codes 0, 1; and Parameter Problem.

    For ICMPv6, these include: Destination Unreachable -- codes 0, 3;
    Time Exceeded -- codes 0, 1; and Parameter Problem -- codes 0, 1,
    2.

    Since these Unreachable messages indicate soft error conditions, a
    TCP implementation MUST NOT abort the connection (MUST-56), and it
    SHOULD make the information available to the application (SHLD-25).
-/

/- RFC 9293 §3.9.1.8, verbatim:

  There MUST be a mechanism for reporting soft TCP error conditions to
  the application (MUST-47).  Generically, we assume this takes the
  form of an application-supplied ERROR_REPORT routine that may be
  upcalled asynchronously from the transport layer:

     ERROR_REPORT(local connection name, reason, subreason)

  The precise encoding of the reason and subreason parameters is not
  specified here.  However, the conditions that are reported
  asynchronously to the application MUST include:

  *  ICMP error message arrived (see Section 3.9.2.2 for description of
     handling each ICMP message type since some message types need to
     be suppressed from generating reports to the application)

  *  Excessive retransmissions (see Section 3.8.3)

  *  Urgent pointer advance (see Section 3.8.5)

  However, an application program that does not want to receive such
  ERROR_REPORT calls SHOULD be able to effectively disable these calls
  (SHLD-20).
-/

/-- ICMP (RFC 9293 §§3.9.1.8, 3.9.2.2).

* "TCP implementations MUST silently discard any received ICMP Source
  Quench messages (MUST-55)": Source Quench is never reported to the
  application (anywhere in the log), never modifies congestion state
  (`CongestionStepOk`), and never aborts (`AbortCloseOk`).
* "the conditions that are reported asynchronously to the application MUST
  include: ICMP error message arrived (see Section 3.9.2.2 for description
  of handling each ICMP message type since some message types need to be
  suppressed from generating reports to the application)" (MUST-47), unless
  the application disabled the reports (SHLD-20): a soft error is reported
  in the response to it.
* Soft errors: "a TCP implementation MUST NOT abort the connection
  (MUST-56)": the response to it holds neither this side's own reset nor
  the deletion for an abort. -/
def IcmpOk (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  (∀ (i t c : Nat), tr[i]? = some (Entry.report t (.icmp false 4 c)) → False) ∧
  (∀ i t e, tr[i]? = some (.icmp t e) → i + 1 < tr.length →
    (e.soft = true → e.seqInFlight a (proj (tr.take i)) = true → reportsOn cfg (tr.take i) = true →
      ∃ t', tr[i + 1]? = some (.report t' (.icmp e.ipv6 e.type e.code))) ∧
    (e.soft = true → ∀ k, i < k → (∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r)) →
      (∀ x m, tr[k]? = some (Entry.sent x m) →
          x.seg.header.flags.rst = true → owedReplies a (proj (tr.take k)) ≠ []) ∧
      ∀ t' : Nat, tr[k]? ≠ some (.wire (.closed t' .abort))))

/-- A reducing explicit report supplies its limit in the same reaction.
An old-style report can use any strictly smaller estimate at or above
`flooredLimit`'s floor, 532 (`minPathMtu4` less the IPv4 header). A quote already larger than the current estimate can leave it
unchanged. Ignored feedback cannot create another reduction. -/
def IcmpPathMtuOk (cfg : LocalConfig) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i t e, tr[i]? = some (.icmp t e) →
    let p := proj (tr.take i)
    let noReduction := ∀ t' limit, tr[i + 1]? ≠ some (.wire (.pathMtuReduced t' limit))
    match e.pathMtuFeedback a p (pathLimit (cfg.pathVersion (if e.ipv6 then .v6 else .v4)) p) with
    | some (.explicit limit) => tr[i + 1]? = some (.wire (.pathMtuReduced t limit))
    | some (.legacy current alreadyBelowQuote) =>
      (∃ limit, minPathMtu4 - 20 ≤ limit ∧ limit < current ∧
        tr[i + 1]? = some (.wire (.pathMtuReduced t limit))) ∨
      (alreadyBelowQuote = true ∧ noReduction)
    | none => noReduction

theorem IcmpPathMtuOk.append_neutral {cfg : LocalConfig} {a : Agreed}
    {tr : List (Entry Message)} (h : IcmpPathMtuOk cfg a tr) (tail : List (Entry Message))
    (notIcmp : ∀ (i t : Nat) (e : IcmpError Message), tail[i]? ≠ some (Entry.icmp t e))
    (notReduction : ∀ (i t n : Nat), tail[i]? ≠ some (Entry.wire (.pathMtuReduced t n))) :
    IcmpPathMtuOk cfg a (tr ++ tail) := by
  intro i t e he
  by_cases hi : i < tr.length
  · rw [List.getElem?_append_left hi] at he
    have hold := h i t e he
    dsimp only at hold ⊢
    rw [List.take_append_of_le_length (Nat.le_of_lt hi)]
    by_cases hn : i + 1 < tr.length
    · rw [List.getElem?_append_left hn]
      exact hold
    · rw [List.getElem?_append_right (Nat.le_of_not_gt hn)]
      have absent : tr[i + 1]? = none := List.getElem?_eq_none (Nat.le_of_not_gt hn)
      cases result : e.pathMtuFeedback a (proj (tr.take i))
          (pathLimit (cfg.pathVersion (if e.ipv6 then .v6 else .v4)) (proj (tr.take i))) with
      | none => exact notReduction _
      | some feedback =>
        rw [result, absent] at hold
        cases feedback with
        | explicit limit => cases hold
        | legacy current below =>
          rcases hold with ⟨limit, _, _, impossible⟩ | ⟨already, _⟩
          · cases impossible
          · exact Or.inr ⟨already, notReduction _⟩
  · rw [List.getElem?_append_right (Nat.le_of_not_gt hi)] at he
    exact False.elim (notIcmp _ t e he)

/- RFC 9293 §3.9.2, verbatim:

  Time to Live (TTL):  The TTL value used to send TCP segments MUST be
     configurable (MUST-49).
-/

/- RFC 9293 §3.9.2.1, verbatim:

  An application MUST be able to specify a source route when it
  actively opens a TCP connection (MUST-51), and this MUST take
  precedence over a source route received in a datagram (MUST-52).

  When a TCP connection is OPENed passively and a packet arrives with a
  completed IP Source Route Option (containing a return route), TCP
  implementations MUST save the return route and use it for all
  segments sent on this connection (MUST-53).  If a different source
-/

/-- Whether the connection was opened passively (the last OPEN call was
`openPassive`, RFC 9293 §3.9.2.1 MUST-53). -/
def openedPassively (tr : List (Entry Message)) : Bool :=
  lastCall tr (fun c => match c with
    | .openPassive _ => some true
    | .openActive .. => some false
    | _ => none) == some true

/-- IP fields of every segment (RFC 9293 §3.9.2).

* "The TTL value used to send TCP segments MUST be configurable (MUST-49)":
  the TTL in force.
* "An application MUST be able to specify a source route when it actively
  opens a TCP connection (MUST-51), and this MUST take precedence over a
  source route received in a datagram (MUST-52)."
* "When a TCP connection is OPENed passively and a packet arrives with a
  completed IP Source Route Option (containing a return route), TCP
  implementations MUST save the return route and use it for all segments
  sent on this connection (MUST-53)." -/
def IpFieldsOk (cfg : EndpointConfig) (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent _ m =>
      m.ttl = ttlNow cfg pe.1 ∧
      match userRoute pe.1 with
      | some r => m.sourceRoute = some r
      | none =>
        openedPassively pe.1 = true → returnRoutes pe.1 ≠ [] →
          ∃ r ∈ returnRoutes pe.1, m.sourceRoute = some r
    | _ => True

/- RFC 9293 §3.9.1.1, verbatim:

  At all other times, a previous segment has either been sent or
  received on this connection, and TCP implementations MUST use the
  same local address that was used in those previous segments (MUST-
  45).
-/

/-- MUST-45: every segment sent uses the local address of the first segment
sent or received on the connection. -/
def LocalAddressOk (tr : List (Entry Message)) : Prop :=
  ∀ (i j : Nat) (x : Tx) (m : SendMore), i < j → tr[j]? = some (Entry.sent x m) →
    (∀ (y : Tx) (n : SendMore), tr[i]? = some (Entry.sent y n) → m.localAddress = n.localAddress) ∧
    (∀ (y : Rx) (n : RecvMore), tr[i]? = some (Entry.received y n) → m.localAddress = n.localAddress)

/- RFC 9293 §3.9.2, verbatim:

  When received options are passed up to TCP from the IP layer, a TCP
  implementation MUST ignore options that it does not understand (MUST-
  50).

  A TCP implementation MAY support the Timestamp (MAY-10) and Record
  Route (MAY-11) Options.
-/

/-- The IP options this TCP understands: the IPv4 Loose and Strict Source
and Record Route options (types 131 and 137), whose return route it saves
(§3.9.2.1). -/
def ipOptionUnderstood (o : Nat × List UInt8) : Bool := o.1 == 131 || o.1 == 137

/-- MUST-50 over the runs an implementation can produce: changing, adding or
removing IP options it does not understand on a received segment leaves a
run it can produce. `runs` is the set of the implementation's endpoint
logs. -/
def IpOptionsIgnored (runs : List (Entry Message) → Prop) : Prop :=
  ∀ tr i x m opts, runs tr → tr[i]? = some (.received x m) →
    opts.filter ipOptionUnderstood = m.ipOptions.filter ipOptionUnderstood →
    runs (tr.set i (.received x { m with ipOptions := opts }))

/-- MUST-50 on one log: a return route is saved only from a source route
option IP passed up. -/
def ReturnRouteFromOptionOk (tr : List (Entry Message)) : Prop :=
  ∀ x m, Entry.received x m ∈ tr → x.arrival.returnRoute.isSome →
    m.ipOptions.any ipOptionUnderstood

/- RFC 9293 §3.9.1.2, verbatim:

  A TCP endpoint MAY implement PUSH flags on SEND calls (MAY-15).  If
  PUSH flags are not implemented, then the sending TCP peer: (1) MUST
  NOT buffer data indefinitely (MUST-60), and (2) MUST set the PSH bit
  in the last buffered segment (i.e., when there is no more queued data
  to be sent) (MUST-61).  The remaining description below assumes the
  PUSH flag is supported on SEND calls.
-/

/-- Sending is held off for a reason the RFCs allow to last indefinitely:
the peer's window is zero (RFC 9293 §3.8.6.1: "A TCP implementation MAY keep
its offered receive window closed indefinitely (MAY-8)"), or the effective
send MSS leaves no room for data (§3.7.1, MUST-16). -/
def sendHeld (net : Network) (a : Agreed) (p : List Event) : Prop :=
  (∃ b, peerAckWindow a p = some (b, 0)) ∨
  ∀ mmsS hdr opt, effSndMss (sendMssNow net.version a p) mmsS hdr opt = 0

/-- MUST-60 over an endless run `r` of the endpoint (`r n` its n-th entry),
for an interface without PUSH flags: whenever data is queued, later new
data is sent, or the connection ends, or from some point on sending stays
held off as `sendHeld` allows. A run whose clock stops is not a run of the
endpoint, so the premise asks that time grows without bound. -/
def NoIndefiniteBuffering (cfg : EndpointConfig) (net : Network) (a : Agreed) (r : Nat → Entry Message) : Prop :=
  let pre (n : Nat) : List (Entry Message) := (List.range n).map r
  cfg.pushFlags = false → (∀ t, ∃ n, t ≤ (r n).time) →
  ∀ n, 0 < queued a (pre n) →
    (∃ k x m, n ≤ k ∧ r k = .sent x m ∧ 0 < newOctets a (proj (pre k)) x.seg) ∨
    (∃ k, n ≤ k ∧ ended (proj (pre k)) = true) ∨
    (∃ k, n ≤ k ∧ ∀ j, k ≤ j → sendHeld net a (proj (pre j)))

/- RFC 9293 §3.8.6, verbatim:

  If the window shrinks to zero, the TCP
  implementation MUST probe it in the standard way (described below)
  (MUST-35).
-/

/- RFC 9293 §3.8.6.1, verbatim:

  The sending TCP peer must regularly transmit at least one octet of
  new data (if available), or retransmit to the receiving TCP peer even
  if the send window is zero, in order to "probe" the window.  This
  retransmission is essential to guarantee that when either TCP peer
  has a zero window the reopening of the window will be reliably
  reported to the other.  This is referred to as Zero-Window Probing
  (ZWP) in other documents.

  Probing of zero (offered) windows MUST be supported (MUST-36).
-/

/-- MUST-35 and MUST-36 over an endless run `r` of the endpoint: whenever the
peer's window is zero and there is data to send (queued by SEND, or sent and
not yet acknowledged), this side later sends a segment carrying an octet of
the stream (new data or a retransmission; not a keep-alive or an <RST>),
unless the connection ends or the window opens first. Applied at every
point, the probes recur for as long as the window stays closed: "must
regularly transmit at least one octet of new data (if available), or
retransmit ... even if the send window is zero". A run whose clock stops is
not a run of the endpoint, so the premise asks that time grows without
bound. -/
def ZeroWindowProbed (a : Agreed) (r : Nat → Entry Message) : Prop :=
  let pre (n : Nat) : List (Entry Message) := (List.range n).map r
  (∀ t, ∃ n, t ≤ (r n).time) →
  ∀ n, (∃ b, peerAckWindow a (proj (pre n)) = some (b, 0)) →
    (0 < queued a (pre n) ∨ sentOctets a (proj (pre n)) ≠ []) →
    (∃ k x m, n ≤ k ∧ r k = .sent x m ∧ streamSend a (proj (pre k)) x.seg = true ∧
      x.seg.data ≠ []) ∨
    (∃ k, n ≤ k ∧ ended (proj (pre k)) = true) ∨
    (∃ k b w, n ≤ k ∧ peerAckWindow a (proj (pre k)) = some (b, w) ∧ 0 < w)

/- RFC 6298 §5, verbatim:

   (5.1) Every time a packet containing data is sent (including a
         retransmission), if the timer is not running, start it running
         so that it will expire after RTO seconds (for the current value
         of RTO).

   (5.2) When all outstanding data has been acknowledged, turn off the
         retransmission timer.

   (5.3) When an ACK is received that acknowledges new data, restart the
         retransmission timer so that it will expire after RTO seconds
         (for the current value of RTO).

   When the retransmission timer expires, do the following:

   (5.4) Retransmit the earliest segment that has not been acknowledged
         by the TCP receiver.
-/

/- RFC 9293 §3.10.8, verbatim:

     RETRANSMISSION TIMEOUT

     *  For any state if the retransmission timeout expires on a segment
        in the retransmission queue, send the segment at the front of the
        retransmission queue again, reinitialize the retransmission timer,
        and return.
-/

/-- RFC 9293 §3.10.8 and RFC 6298 §5 over an endless run `r` of the endpoint
(`r n` its n-th entry): the retransmission timer runs while anything is
outstanding (5.1, 5.2; 5.3 restarts it), it expires after RTO seconds, and
on expiry "Retransmit the earliest segment that has not been acknowledged"
(5.4). So whenever SND.UNA is outstanding, a later segment of the stream
carries it again, unless it is acknowledged first or the connection ends (a
timeout close, §3.8.3, or any other). `RetransmittedOnExpiry` states the
same of a complete log, where the expiries are entries of the log; on an
endless run the timer's expiry is itself the obligation. A run whose clock
stops is not a run of the endpoint, so the premise asks that time grows
without bound. -/
def RetransmittedInRun (a : Agreed) (r : Nat → Entry Message) : Prop :=
  let pre (n : Nat) : List (Entry Message) := (List.range n).map r
  (∀ t, ∃ n, t ≤ (r n).time) →
  ∀ n y, earliestOutstanding a (proj (pre n)) = some y →
    (∃ k x m, n ≤ k ∧ r k = .sent x m ∧ streamSend a (proj (pre k)) x.seg = true ∧
      occupies x.seg y = true) ∨
    (∃ k, n ≤ k ∧ outstanding (sndState a (proj (pre k))) y = false) ∨
    (∃ k, n ≤ k ∧ ended (proj (pre k)) = true)

/- RFC 9293 §3.10.1, verbatim:

   CLOSED STATE (i.e., TCB does not exist)

   [...]  If active and the remote socket is unspecified, return
      "error: remote socket unspecified"; if active and the remote
      socket is specified, issue a SYN segment.  An initial send
      sequence number (ISS) is selected.  A SYN segment of the form
      <SEQ=ISS><CTL=SYN> is sent.
-/

/- RFC 9293 §3.10.4, verbatim:

   LISTEN STATE

   *  Any outstanding RECEIVEs are returned with "error: closing"
      responses.  Delete TCB, enter CLOSED state, and return.

   SYN-SENT STATE

   *  Delete the TCB and return "error: closing" responses to any queued
      SENDs, or RECEIVEs.

   SYN-RECEIVED STATE

   *  If no SENDs have been issued and there is no pending data to send,
      then form a FIN segment and send it, and enter FIN-WAIT-1 state;
      otherwise, queue for processing after entering ESTABLISHED state.

   ESTABLISHED STATE

   *  Queue this until all preceding SENDs have been segmentized, then
      form a FIN segment and send it.  In any case, enter FIN-WAIT-1
      state.
   [...]
   CLOSE-WAIT STATE

   *  Queue this request until all preceding SENDs have been
      segmentized; then send a FIN segment, enter LAST-ACK state.
-/

/- RFC 9293 §3.10.5, verbatim:

     SYN-RECEIVED STATE

     ESTABLISHED STATE

     FIN-WAIT-1 STATE

     FIN-WAIT-2 STATE

     CLOSE-WAIT STATE

     *  Send a reset segment:

        <SEQ=SND.NXT><CTL=RST>

     *  All queued SENDs and RECEIVEs should be given "connection reset"
        notification; all segments queued for transmission (except for the
        RST formed above) or retransmission should be flushed.  Delete the
        TCB, enter CLOSED state, and return.

     CLOSING STATE

     LAST-ACK STATE

     TIME-WAIT STATE

     *  Respond with "ok" and delete the TCB, enter CLOSED state, and
        return.
-/

/-- RFC 9293 §§3.10.1, 3.10.4, 3.10.5 over an endless run `r` of the endpoint
(`r n` its n-th entry): the application's calls are carried out, as
`EndpointFinished` says of a complete log.

* ABORT: in every state the TCB is deleted (§3.10.5), so after an ABORT the
  connection ends.
* CLOSE: in LISTEN and SYN-SENT the TCB is deleted; in ESTABLISHED and
  CLOSE-WAIT the FIN goes out once "all preceding SENDs have been
  segmentized"; in SYN-RECEIVED likewise, at once when no SEND was issued,
  else after entering ESTABLISHED (§3.10.4). So after a CLOSE this side's
  FIN goes out or the connection ends, unless from some point on the data
  before the FIN stays queued with sending held off as `sendHeld` allows
  (MUST-60 lets that last), or the connection stays in SYN-RECEIVED with a
  SEND issued.
* An active OPEN for a valid remote address, made while the connection had
  sent and processed nothing: "issue a SYN segment" (§3.10.1), so an
  initial <SYN> goes out or the connection ends.

A run whose clock stops is not a run of the endpoint, so the premise asks
that time grows without bound. -/
def CallsCarriedOutInRun (net : Network) (a : Agreed) (r : Nat → Entry Message) : Prop :=
  let pre (n : Nat) : List (Entry Message) := (List.range n).map r
  (∀ t, ∃ n, t ≤ (r n).time) →
  ∀ n,
    ((pre n).any Entry.abortCall = true → ∃ k, n ≤ k ∧ ended (proj (pre k)) = true) ∧
    ((pre n).any Entry.closeCall = true →
      (∃ k, n ≤ k ∧ ((ourFinSeq (proj (pre k))).isSome || ended (proj (pre k))) = true) ∨
      (∃ k, n ≤ k ∧ ∀ j, k ≤ j →
        (0 < queued a (pre j) ∧ sendHeld net a (proj (pre j))) ∨
        (phase a (proj (pre j)) = .synReceived ∧ 0 < written (pre j)))) ∧
    (∀ t l rt, r n = .user t (.openActive l false rt) → net.remoteInvalid = false →
      phase a (proj (pre n)) = .start →
      (∃ k x m, n < k ∧ r k = .sent x m ∧ x.seg.isInitialSyn = true) ∨
      (∃ k, n ≤ k ∧ ended (proj (pre k)) = true))

/- RFC 9293 §3.7.3, verbatim:

  As a result, when the effective MTU of an interface varies packet-to-
  packet, TCP implementations SHOULD use the smallest effective MTU of
  the interface to calculate the value to advertise in the MSS Option
  (SHLD-6).
-/

/- RFC 9293 §3.7.1, verbatim:

  The MSS value to be sent in an MSS Option should be equal to the
  effective MTU minus the fixed IP and TCP headers.  By ignoring both
  IP and TCP Options when calculating the value for the MSS Option, if
  there are any IP or TCP Options to be sent in a packet, then the
  sender must decrease the size of the TCP data accordingly.  RFC 6691
  [43] discusses this in greater detail.
-/

/-- The fixed IP header: 20 octets for IPv4 (RFC 791), 40 for IPv6
(RFC 8200). -/
def fixedIpHeaderLen : IpVersion → Nat
  | .v4 => 20
  | .v6 => 40

/-- SHLD-6: the MSS a SYN advertises is the smallest effective MTU the
interface reported, less the fixed IP and TCP headers (§3.7.1, "should be
equal to the effective MTU minus the fixed IP and TCP headers"). -/
def MssFromSmallestMtuOk (net : Network) (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x _ =>
      ∀ v ∈ x.seg.mssValues,
        ∀ mtus, (pe.1.reverse.findSome? fun e => match e with
            | .interfaceMtus _ ms => some ms
            | _ => none) = some mtus →
          ∀ m, mtus.min? = some m → v = m - fixedIpHeaderLen net.version - fixedHeaderLen
    | _ => True

/-! ## Host-level OPEN rules (RFC 9293 §3.9.1.1, §3.10.1) -/

/- RFC 9293 §3.10.1, verbatim:

   *  If the caller does not have access to the local socket specified,
      return "error: connection illegal for this process".  If there is
      no room to create a new connection, return "error: insufficient
      resources".
-/

/-- Why a passive OPEN was refused (RFC 9293 §3.9.1.1 MUST-42, §3.10.1):
every refusal must be one of the concrete RFC reasons, never an unconstrained
catch-all that could bypass MUST-42. -/
inductive OpenRefusal where
  | portInUse
  | insufficientResources
  | accessDenied
deriving DecidableEq, Repr

/-- One entry of the host's log: an entry of the connection record `nm`
(carrying the local port when an OPEN names it), or a passive OPEN for
`localPort` that returned an error. -/
inductive HostEntry (Message : Type) where
  | conn (nm : Nat) (e : Entry Message) (port : Option UInt16 := none)
  | refused (t : Nat) (localPort : UInt16) (why : OpenRefusal)

/-- The log of one record. -/
def recordLog (h : List (HostEntry Message)) (nm : Nat) : List (Entry Message) :=
  h.filterMap fun e => match e with
    | .conn n x _ => if n == nm then some x else none
    | _ => none

/-- The local port of a record: from its passive/active OPEN port if recorded,
or from the segments it sent or received. -/
def recordPort (h : List (HostEntry Message)) (nm : Nat) : Option UInt16 :=
  h.findSome? fun e => match e with
    | .conn n x p =>
      if n == nm then
        match p with
        | some port => some port
        | none =>
          match x.event? with
          | some (.sent s) => some s.seg.header.srcPort
          | some (.received r) => some r.seg.header.dstPort
          | _ => none
      else none
    | _ => none

/- RFC 9293 §3.9.1.1, verbatim:

  Every passive OPEN call either creates a new connection record in
  LISTEN state, or it returns an error; it MUST NOT affect any
  previously created connection record (MUST-41).

  A TCP implementation that supports multiple concurrent connections
  MUST provide an OPEN call that will functionally allow an application
  to LISTEN on a port while a connection block with the same local port
  is in SYN-SENT or SYN-RECEIVED state (MUST-42).
-/

/-- RFC 9293 §3.9.1.1: "Every passive OPEN call either creates a new
connection record in LISTEN state, or it returns an error; it MUST NOT
affect any previously created connection record (MUST-41)": a passive OPEN
starts a record with no earlier entry.

"A TCP implementation that supports multiple concurrent connections MUST
provide an OPEN call that will functionally allow an application to LISTEN
on a port while a connection block with the same local port is in SYN-SENT
or SYN-RECEIVED state (MUST-42)": a passive OPEN on a port is not refused
for the port being in use when every record on that port is in SYN-SENT or
SYN-RECEIVED (`agreedOf` gives each record's agreed values). -/
def HostOpenOk (agreedOf : Nat → Agreed) (h : List (HostEntry Message)) : Prop :=
  (∀ (i : Nat) n t l p, h[i]? = some (HostEntry.conn n (.user t (.openPassive l)) p) →
    ∀ j : Nat, j < i → ∀ e p', h[j]? ≠ some (HostEntry.conn n e p')) ∧
  (∀ (i : Nat) t port, h[i]? = some (HostEntry.refused t port .portInUse) →
    ∃ n, recordPort (h.take i) n = some port ∧ ended (proj (recordLog (h.take i) n)) = false ∧
      phase (agreedOf n) (proj (recordLog (h.take i) n)) ≠ .synSent ∧
      phase (agreedOf n) (proj (recordLog (h.take i) n)) ≠ .synReceived ∧
      (phase (agreedOf n) (proj (recordLog (h.take i) n)) ≠ .start ∨
        listening (recordLog (h.take i) n) = true))

/- RFC 5961 §3.2, verbatim:

  3) If the RST bit is set and the sequence number does not exactly
     match the next expected sequence value, yet is within the current
     receive window (RCV.NXT < SEG.SEQ < RCV.NXT+RCV.WND), TCP MUST
     send an acknowledgment (challenge ACK):
-/

/- RFC 5961 §4.2, verbatim:

  1) If the SYN bit is set, irrespective of the sequence number, TCP
     MUST send an ACK (also referred to as challenge ACK) to the remote
     peer:
-/

/-- The arrival `x` after the log `p` was answered with a challenge ACK
(RFC 5961 §3.2 step 3, §4.2 step 1): an <RST> under the RST mitigation, or a
<SYN> under the SYN mitigation outside a passively opened SYN-RECEIVED, in
SYN-RECEIVED or a synchronized state, not rejected by PAWS, whose action is
the ACK (`ChallengeOk`). -/
def challengeAnswered (lcfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx) : Bool :=
  (phase a p == .synReceived || phase a p == .synchronized) &&
  x.d.action == .replyAck && x.d.verdict != .rejectSendAck && x.d.verdict != .dropMissingTs &&
  ((x.seg.header.flags.rst && lcfg.rfc5961Rst) ||
    (x.seg.header.flags.syn && !x.seg.header.flags.rst && lcfg.rfc5961Syn &&
      !relistens a p))

/- RFC 5961 §7, verbatim:

  In order to alleviate multiple RSTs/SYNs from triggering multiple
  challenge ACKs, an ACK throttling mechanism is suggested as follows:

  1) The system administrator can configure the number of challenge
     ACKs that can be sent out in a given interval.  For example, in
     any 5 second window, no more than 10 challenge ACKs should be
     sent.
-/

/-- RFC 5961 §7: the throttling mechanism withholds a challenge ACK
(`RxDecision.throttled`, which `ChallengeOk` lets drop the segment without
the ACK) only when "the number of challenge ACKs that can be sent out in a
given interval" already went out: at least `challengeLimitNow` arrivals of
this connection were answered with a challenge ACK (`challengeAnswered`)
less than `challengeIntervalNow` ms before this arrival. Below that number
the challenge ACK of RFC 5961 §3.2 step 3 and §4.2 step 1 ("TCP MUST send an
acknowledgment") is sent.

The limit may also be the host's ("The system administrator can configure
the number of challenge ACKs that can be sent out in a given interval";
§7 item 2: "to accommodate different perceived levels of threat and/or
system resources"). A challenge ACK withheld by it carries
`RxDecision.hostThrottled`, which needs a configured host limit
(`LocalConfig.hostChallengeLimit`); the host rule
`HostCalls.HostChallengeThrottleOk` (`core/verification/rfc-form`), which
sees every connection's arrivals, allows it only once that many challenge
ACKs of the host went out within the interval. -/
def ChallengeThrottleOk (lcfg : LocalConfig) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry Message)) : Prop :=
  ∀ i x m, tr[i]? = some (.received x m) →
    (x.d.hostThrottled = true → x.d.throttled = true ∧ lcfg.hostChallengeLimit.isSome = true) ∧
    (x.d.throttled = true → x.d.hostThrottled = true ∨
      invalidAckPaced lcfg a (proj (tr.take i)) x.t = true ∨
      challengeLimitNow cfg (tr.take i) ≤
        ((List.range i).filter fun j =>
          match (tr[j]? : Option (Entry Message)) with
          | some (.received y _) =>
            challengeAnswered lcfg a (proj (tr.take j)) y &&
              decide (x.t < y.t + challengeIntervalNow cfg (tr.take i))
          | _ => false).length)

/-- A receive has a valid challenge decision at its place in the log. -/
def ChallengeArrivalOk (lcfg : LocalConfig) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry Message)) (x : Rx) : Prop :=
  (x.d.hostThrottled = true → x.d.throttled = true ∧ lcfg.hostChallengeLimit.isSome = true) ∧
  (x.d.throttled = true → x.d.hostThrottled = true ∨
    invalidAckPaced lcfg a (proj tr) x.t = true ∨
    challengeLimitNow cfg tr ≤
      ((List.range tr.length).filter fun j =>
        match (tr[j]? : Option (Entry Message)) with
        | some (.received y _) => challengeAnswered lcfg a (proj (tr.take j)) y &&
            decide (x.t < y.t + challengeIntervalNow cfg tr)
        | _ => false).length)

/-- Appending an entry leaves previous challenge decisions valid. For a
receive, the appended entry needs its own decision at the old prefix. -/
theorem ChallengeThrottleOk.snoc
    {lcfg : LocalConfig} {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {e : Entry Message}
    (h : ChallengeThrottleOk lcfg cfg a tr)
    (last : ∀ x m, e = .received x m → ChallengeArrivalOk lcfg cfg a tr x) :
    ChallengeThrottleOk lcfg cfg a (tr ++ [e]) := by
  intro i x m received
  have bound := (List.getElem?_eq_some_iff.mp received).1
  simp only [List.length_append, List.length_singleton] at bound
  have before : i ≤ tr.length := by omega
  have prefixEq : (tr ++ [e]).take i = tr.take i := List.take_append_of_le_length before
  have sameCount :
      (List.range i).filter (fun j =>
        match ((tr ++ [e])[j]? : Option (Entry Message)) with
        | some (.received y _) =>
          challengeAnswered lcfg a (proj ((tr ++ [e]).take j)) y &&
            decide (x.t < y.t + challengeIntervalNow cfg (tr.take i))
        | _ => false) =
      (List.range i).filter (fun j =>
        match (tr[j]? : Option (Entry Message)) with
        | some (.received y _) =>
          challengeAnswered lcfg a (proj (tr.take j)) y &&
            decide (x.t < y.t + challengeIntervalNow cfg (tr.take i))
        | _ => false) := by
    apply List.filter_congr
    intro j member
    have hj := Nat.lt_of_lt_of_le (List.mem_range.mp member) before
    rw [List.getElem?_append_left hj, List.take_append_of_le_length (Nat.le_of_lt hj)]
  rw [prefixEq, sameCount]
  rcases Nat.lt_or_eq_of_le before with earlier | atEnd
  · rw [List.getElem?_append_left earlier] at received
    exact h i x m received
  · subst i
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at received
    rw [List.take_length]
    exact last x m (Option.some.inj received)

/-- A non-receive entry leaves the challenge ACK count at each
previous arrival unchanged. -/
theorem ChallengeThrottleOk.snoc_nonReceive
    {lcfg : LocalConfig} {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {e : Entry Message}
    (h : ChallengeThrottleOk lcfg cfg a tr) (notReceived : ∀ x m, e ≠ .received x m) :
    ChallengeThrottleOk lcfg cfg a (tr ++ [e]) :=
  h.snoc (fun x m isReceived => (notReceived x m isReceived).elim)

/-! ## The MUST rules together -/

/- RFC 9293 §3.8.6.2.1 (MUST-38) and §3.8.6.2.2 (MUST-39):
   RFC 9293 mandates SWS avoidance on both sender (MUST-38) and receiver
   (MUST-39), while presenting the concrete algorithms as recommended /
   suggested (`SenderSwsOk` and `ReceiverSwsOk` in `EndpointRecommended`).
   In `EndpointTrace`, `WindowUpdateBackedOk` enforces the minimal receiver
   window-update discipline (RFC 5681 §4.2). -/

/- RFC 9293 §3.6, verbatim:

  If the local TCP connection is closed by the remote side due to a FIN
  or RST received from the remote side, then the local application MUST
  be informed whether it closed normally or was aborted (MUST-12).
-/

/-- Reverse soundness of upward `Report` entries (RFC 9293 §§3.6 MUST-12,
3.8.3 MUST-20, 3.8.5 MUST-32/33, 3.9.1.8 MUST-47, 3.10.4, 3.10.8):
every `.report t r` must be backed by the corresponding qualifying event:
* `.closedNormally`: in the response to `.wire (.closed _ .finished)`, `.timeWaitDone` or `.handOff`;
* `.aborted`: in the response to a peer `.reset`, `.wire (.closed _ .abort)`,
  `.wire (.closed _ .timeout)`, `.user _ .abort`, or `.reclaimed`;
* `.refused`: in the response to a peer `.reset` taken in SYN-RECEIVED;
* `.closing`: in the response to `.user _ .close` in `Phase.start` or `.synSent` with queued data;
* `.urgent n`: in the immediate reaction burst of a qualifying urgent arrival with `n = uOff - consumed`;
* `.icmp ipv6 typ code`: in the response to a matching non-Source-Quench in-flight `.icmp` event;
* `.excessiveRetransmission`: only when R1 has been reached on an outstanding position with probes unanswered;
* `.userTimeout`: in the response to a user-timeout expiry or user-timeout close;
* `.abandoned n`: application report telling the user that queued SEND octets
  were dropped when a passively opened SYN-RECEIVED connection returned to
  LISTEN — in the response to either a peer segment returning to LISTEN
  (`.received x m` with `x.d.action = .toListen`: peer `<RST>` or in-window
  `<SYN>`) or a passive return-to-LISTEN wire close (`.wire (.closed tc c)`
  with `c = .hardIcmp true` or `c = .toListenTimeout`), while its SENDs are
  queued (`0 < queued`), with `n` at least as many octets as are queued (`n`
  accumulates across earlier such connections on the same listener whose report
  the user has not yet taken). -/
def ReportSoundOk (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i t (r : Report), tr[i]? = some (Entry.report t r) →
    match r with
    | .closedNormally =>
      ∃ j tc c, inResponse tr j i = true ∧ tr[j]? = some (.wire (.closed tc c)) ∧
        (c = .finished ∨ c = .timeWaitDone ∨ c = .handOff)
    | .aborted =>
      (∃ j x m, inResponse tr j i = true ∧ tr[j]? = some (.received x m) ∧ x.d.action = .reset) ∨
      (∃ j tc, inResponse tr j i = true ∧ tr[j]? = some (.wire (.closed tc .abort))) ∨
      (∃ j tc, inResponse tr j i = true ∧ tr[j]? = some (.wire (.closed tc .timeout))) ∨
      (∃ j tu, inResponse tr j i = true ∧ tr[j]? = some (.user tu .abort)) ∨
      (∃ j trc, inResponse tr j i = true ∧ tr[j]? = some (.reclaimed trc))
    | .refused =>
      ∃ j x m, inResponse tr j i = true ∧ tr[j]? = some (.received x m) ∧ x.d.action = .reset ∧
        phase a (proj (tr.take j)) = .synReceived
    | .closing =>
      ∃ j tu, inResponse tr j i = true ∧ tr[j]? = some (.user tu .close) ∧
        (phase a (proj (tr.take j)) = .start ∨ phase a (proj (tr.take j)) = .synSent) ∧
        0 < queued a (tr.take j)
    | .urgent n =>
      ∃ j x m, j < i ∧ i < reactionEnd tr j ∧ tr[j]? = some (.received x m) ∧
        x.d.action = .process ∧
        let p := proj (tr.take j)
        phase a (p ++ [.received x]) = .synchronized ∧ (peerFinSeq a p).isNone = true ∧
        let consumed := (receivedStream (tr.take j)).length
        ∃ uOff, rxUrgentOffset a p x = some uOff ∧ consumed < uOff ∧
          (match rcvUpOffset a p with
           | none => true
           | some v => decide (v ≤ consumed) || decide (v < uOff)) = true ∧
          n = uOff - consumed
    | .icmp ipv6 typ code =>
      ∃ j ti e, inResponse tr j i = true ∧ tr[j]? = some (.icmp ti e) ∧
        e.ipv6 = ipv6 ∧ e.type = typ ∧ e.code = code ∧
        e.sourceQuench = false ∧ e.seqInFlight a (proj (tr.take j)) = true
    | .excessiveRetransmission =>
      ∃ y, (outstanding (sndState a (proj (tr.take i))) y = true ∨
            earliestRtoPosition a (tr.take i) = some y) ∧
        reached a (tr.take i) y t (thresholds cfg a (tr.take i) y).1 = true ∧
        probesAnswered a (proj (tr.take i)) = false
    | .userTimeout =>
      (∃ j te, inResponse tr j i = true ∧ tr[j]? = some (.timerExpired te) ∧
        userTimeoutExpiredAt a (tr.take j) te = true) ∨
      (∃ j tc, inResponse tr j i = true ∧ tr[j]? = some (.wire (.closed tc .timeout)) ∧
        userTimeoutExpiredAt a (tr.take j) tc = true)
    | .abandoned n =>
      (∃ j x m, inResponse tr j i = true ∧ tr[j]? = some (.received x m) ∧
        x.d.action = .toListen ∧
        0 < queued a (tr.take j) ∧ queued a (tr.take j) ≤ n) ∨
      (∃ j tc c, inResponse tr j i = true ∧ tr[j]? = some (.wire (.closed tc c)) ∧
        (c = .hardIcmp true ∨ c = .toListenTimeout) ∧
        0 < queued a (tr.take j) ∧ queued a (tr.take j) ≤ n)

/- RFC 9293 §3.4.1, verbatim:

  A TCP implementation MUST use the above type of "clock" for clock-
  driven selection of initial sequence numbers (MUST-8), and SHOULD
  generate its initial sequence numbers with the expression:

     ISN = M + F(localip, localport, remoteip, remoteport, secretkey)
-/

/-- MUST-8, read as binding the ISS itself:
"clock-driven selection of initial sequence numbers" means the first SYN
(or SYN,ACK) of a connection that did not reopen from TIME-WAIT carries
ISS = M(t) + F(conn), M the ISN clock (`LocalConfig.isnClock`, of the type
`IsnClockOk` states) and F the keyed offset (`LocalConfig.isnOffset`,
`IsnKeyedOk`): `IsnFormulaOk`. A connection reopened from TIME-WAIT keeps
the MAY-2 rule (`ReopenIsnOk`: an ISS larger than the old connection's). -/
def IsnClockDrivenOk (net : Network) (cfg : LocalConfig) (a : Agreed)
    (tr : List (Entry Message)) (reopened : Bool) : Prop :=
  reopened = false → ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x _ => IsnFormulaOk net cfg a (proj pe.1) x
    | _ => True

/-- A non-send entry leaves all initial sequence choices unchanged. -/
theorem IsnClockDrivenOk.snoc_nonSend
    {net : Network} {cfg : LocalConfig} {a : Agreed}
    {tr : List (Entry Message)} {e : Entry Message} {reopened : Bool}
    (h : IsnClockDrivenOk net cfg a tr reopened) (notSent : ∀ x m, e ≠ .sent x m) :
    IsnClockDrivenOk net cfg a (tr ++ [e]) reopened := by
  intro fresh pe member
  rw [prefixes_append_singleton, List.mem_append] at member
  rcases member with old | new
  · exact h fresh pe old
  · simp only [List.mem_singleton] at new
    subst pe
    cases e <;> dsimp only
    exact (notSent _ _ rfl).elim

/-- Host-scoped relaxation of `IsnClockDrivenOk`: the first SYN (or SYN,ACK)
of a fresh/passive connection opened directly from a completed TIME-WAIT hand-off
(`handedOff = true`) selects an ISS larger than the old connection's (`ReopenIsnOk`,
RFC 9293 §3.6.1 MAY-2) rather than the un-clamped ISN formula; that of a
connection opened from a SYN cookie (`cookie = true`) carries the cookie
("they encode most of the state ... into the sequence number transmitted on
the SYN-ACK", RFC 4987 §3.6), so it is not clock-driven. Standalone traces
and other connections default to `handedOff = false` and `cookie = false`,
keeping `IsnClockDrivenOk`. -/
def IsnClockDrivenOkWith (handedOff cookie : Bool) (net : Network) (cfg : LocalConfig)
    (a : Agreed) (tr : List (Entry Message)) (reopened : Bool) : Prop :=
  handedOff = false → cookie = false → IsnClockDrivenOk net cfg a tr reopened

theorem isnClockDrivenOkWith_false_iff (net : Network) (cfg : LocalConfig)
    (a : Agreed) (tr : List (Entry Message)) (reopened : Bool) :
    IsnClockDrivenOkWith false false net cfg a tr reopened ↔
      IsnClockDrivenOk net cfg a tr reopened :=
  ⟨fun h => h rfl rfl, fun h _ _ => h⟩

/-- A non-send entry leaves all initial sequence choices unchanged under `IsnClockDrivenOkWith`. -/
theorem IsnClockDrivenOkWith.snoc_nonSend
    {handedOff cookie : Bool} {net : Network} {cfg : LocalConfig} {a : Agreed}
    {tr : List (Entry Message)} {e : Entry Message} {reopened : Bool}
    (h : IsnClockDrivenOkWith handedOff cookie net cfg a tr reopened)
    (notSent : ∀ x m, e ≠ .sent x m) :
    IsnClockDrivenOkWith handedOff cookie net cfg a (tr ++ [e]) reopened :=
  fun hf hc => (h hf hc).snoc_nonSend notSent

/-- A correct endpoint log: its protocol log is a `TcpProtoSpec.ValidTrace`,
and the endpoint's values and observations meet the MUST rules above. -/
def EndpointTrace {Secret : Type} (cfgOf : Secret → LocalConfig)
    (secret : Secret) (net : Network) (tolPpm : Nat) (cfg : EndpointConfig)
    (a : Agreed) (tr : List (Entry Message)) (reopened : Bool := false)
    (staleOffer : Nat → List (Option Bool) := fun _ => [])
    (handedOff : Bool := false) (cookie : Bool := false) : Prop :=
  ShapeOk tr ∧ EntryTimesOk tr ∧ cfg.Valid ∧
  (cfgOf secret).timestampsForNew = cfg.timestampsForNew ∧
  ValidTrace cfgOf secret net tolPpm a (proj tr) ∧
  RttClearOk cfg.rto a tr ∧ RetransmitTimingOkFor cfg.rto a tr (cfgOf secret).delayedPathMtuRetry ∧ TimeoutResendOk a tr ∧
  RttSamplesOk a tr ∧ RttPerRttOkWith cookie a tr ∧
  R1Ok cfg a tr ∧ R2Ok cfg a tr ∧ TimeoutCloseOk cfg a tr ∧ KeepAliveOk cfg a tr ∧
  CongestionRecordsOk (cfgOf secret) cfg.rto net a tr ∧ CaPerRttOk a tr ∧ CwndBoundOk a tr ∧ EceTimerOk cfg.rto a tr ∧
  EcnResponseOk a tr ∧ CwndReducedOk a tr ∧
  CloseReportOk a tr ∧ UrgentReportOk a tr ∧ SendUrgentOk a tr ∧ WindowUpdateBackedOk a tr ∧
  UserCallsStateOk a tr reopened ∧
  OpenOk net tr ∧ PushOk cfg a tr ∧ (IcmpOk cfg a tr ∧ IcmpPathMtuOk (cfgOf secret) a tr) ∧
  IpFieldsOk cfg tr ∧ LossRecoveryOk a tr cfg.rto ∧ LocalAddressOk tr ∧ ReturnRouteFromOptionOk tr ∧
  SendDataOk a tr ∧ SendAfterCloseOk tr ∧ FinAfterCloseOk a tr ∧ AbortCallOk tr ∧ ReceiveDataOk a tr ∧
  AbortCloseOk net (cfgOf secret) a tr (if (cfgOf secret).keepAliveAbortRst then some cfg else none) ∧
    RefusedOk net a tr reopened ∧ CloseCallOk a tr reopened ∧
  LossDetectedOk a tr ∧ SynRequiresOpenOk a tr reopened ∧ UserTimeoutOk a tr ∧ ReportSoundOk cfg a tr ∧
  TimestampOfferOkWith staleOffer a tr reopened ∧
  ChallengeThrottleOk (cfgOf secret) cfg a tr ∧
    IsnClockDrivenOkWith handedOff cookie net (cfgOf secret) a tr reopened ∧
  OrphanCloseOk cfg a tr

/- RFC 9293 §3.10.8, verbatim:

     RETRANSMISSION TIMEOUT

     *  For any state if the retransmission timeout expires on a segment
        in the retransmission queue, send the segment at the front of the
        retransmission queue again, reinitialize the retransmission timer,
        and return.
-/

/-- RFC 9293 §3.10.8: when "the retransmission timeout expires on a segment
in the retransmission queue, send the segment at the front of the
retransmission queue again". In a complete log, after each expiry with
SND.UNA outstanding, a later segment of the stream carries SND.UNA again,
unless that position was acknowledged by the end of the log or the
connection is over. -/
def RetransmittedOnExpiry (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i t y, tr[i]? = some (.timerExpired t) → earliestOutstanding a (proj (tr.take i)) = some y →
    (∃ j x m, i < j ∧ tr[j]? = some (.sent x m) ∧ streamSend a (proj (tr.take j)) x.seg = true ∧
      occupies x.seg y = true) ∨
    outstanding (sndState a (proj tr)) y = false ∨ ended (proj tr) = true

/- RFC 9293 §3.10.1, verbatim:

   CLOSED STATE (i.e., TCB does not exist)

   *  Create a new transmission control block (TCB) to hold connection
      state information.  Fill in local socket identifier, remote
      socket, Diffserv field, security/compartment, and user timeout
      information.  Note that some parts of the remote socket may be
      unspecified in a passive OPEN and are to be filled in by the
      parameters of the incoming SYN segment.  Verify the security and
      Diffserv value requested are allowed for this user, if not, return
      "error: Diffserv value not allowed" or "error: security/
      compartment not allowed".  If passive, enter the LISTEN state and
      return.  If active and the remote socket is unspecified, return
      "error: remote socket unspecified"; if active and the remote
      socket is specified, issue a SYN segment.  An initial send
      sequence number (ISS) is selected.  A SYN segment of the form
      <SEQ=ISS><CTL=SYN> is sent.  Set SND.UNA to ISS, SND.NXT to ISS+1,
      enter SYN-SENT state, and return.
   [...]
   LISTEN STATE

   *  If the OPEN call is active and the remote socket is specified,
      then change the connection from passive to active, select an ISS.
      Send a SYN segment, set SND.UNA to ISS, SND.NXT to ISS+1.  Enter
      SYN-SENT state.
-/

/-- RFC 9293 §3.10.1, §3.10.7.3: an active OPEN in CLOSED or LISTEN ("if active
and the remote socket is specified, issue a SYN segment ... A SYN segment of the
form <SEQ=ISS><CTL=SYN> is sent"; in LISTEN "Send a SYN segment"; or if a peer
`<SYN>` arrives first in SYN-SENT, "enter SYN-RECEIVED, form a SYN,ACK
segment"). In a complete log, after an active OPEN for a remote address that is
valid (MUST-46 refuses the others, `OpenOk`), made while the connection had sent
and processed nothing (`Phase.start`), a SYN segment of this side (`isSyn`) went
out, or the connection is over. -/
def ActiveOpenSentOk (net : Network) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i t l r, tr[i]? = some (.user t (.openActive l false r)) → net.remoteInvalid = false →
    phase a (proj (tr.take i)) = .start →
    (∃ j x m, i < j ∧ tr[j]? = some (.sent x m) ∧ x.seg.isSyn = true) ∨ ended (proj tr) = true

/- RFC 9293 §3.10.8, verbatim:

   USER TIMEOUT

   *  For any state if the user timeout expires, flush all queues,
      signal the user "error: connection aborted due to user timeout" in
      general and for any outstanding calls, delete the TCB, enter the
      CLOSED state, and return.
-/

/-- Every ACK of once-sent data has its required RTT sample by the end of
its reaction burst, including the burst at the end of the current log. -/
def PendingRttSamplesOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i j s n x m, i < j → tr[i]? = some (.sent s n) → tr[j]? = some (.received x m) →
    streamSend a (proj (tr.take i)) s.seg = true → sentOnce a (tr.take j) i s →
    (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj (tr.take j))) y = true ∧
      lt32 y (sndState a (proj (tr.take (j + 1)))).una = true) →
    RttSamplingPossible a tr i j →
    ∃ k, i < k ∧ k < reactionEnd tr j ∧ ∃ t r, tr[k]? = some (.rtt t r)

theorem PendingRttSamplesOk.rttPerRttOk {a : Agreed} {tr : List (Entry Message)}
    (h : PendingRttSamplesOk a tr) : RttPerRttOk a tr :=
  fun i j s n x m hij _ => h i j s n x m hij

/-- `PendingRttSamplesOk` for a connection that may have opened from a SYN
cookie (RFC 4987 §3.6): the same rule, except that the <SYN,ACK> of a cookie
connection (`cookie = true`) owes no measurement, as in `RttPerRttOkWith`. -/
def PendingRttSamplesOkWith (cookie : Bool) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i j s n x m, i < j → tr[i]? = some (.sent s n) → tr[j]? = some (.received x m) →
    (cookie = false ∨ s.seg.header.flags.syn = false) →
    streamSend a (proj (tr.take i)) s.seg = true → sentOnce a (tr.take j) i s →
    (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj (tr.take j))) y = true ∧
      lt32 y (sndState a (proj (tr.take (j + 1)))).una = true) →
    RttSamplingPossible a tr i j →
    ∃ k, i < k ∧ k < reactionEnd tr j ∧ ∃ t r, tr[k]? = some (.rtt t r)

/-- `PendingRttSamplesOk` gives the rule with any cookie flag. -/
theorem PendingRttSamplesOk.withCookie {a : Agreed} {tr : List (Entry Message)}
    (h : PendingRttSamplesOk a tr) (cookie : Bool) : PendingRttSamplesOkWith cookie a tr :=
  fun i j s n x m hij hs hx _ => h i j s n x m hij hs hx

/-- Without a cookie the rule is `PendingRttSamplesOk`. -/
theorem pendingRttSamplesOkWith_false_iff (a : Agreed) (tr : List (Entry Message)) :
    PendingRttSamplesOkWith false a tr ↔ PendingRttSamplesOk a tr :=
  ⟨fun h i j s n x m hij hs hx => h i j s n x m hij hs hx (Or.inl rfl),
    fun h => h.withCookie false⟩

theorem PendingRttSamplesOkWith.rttPerRttOkWith {cookie : Bool} {a : Agreed}
    {tr : List (Entry Message)} (h : PendingRttSamplesOkWith cookie a tr) :
    RttPerRttOkWith cookie a tr :=
  fun i j s n x m hij _ => h i j s n x m hij

/-- No mandatory next-entry report, congestion/RTT record, or deletion is left
pending at the end of a finished endpoint log (`CloseReportOk` MUST-12,
`UrgentReportOk` MUST-32, `IcmpOk` MUST-47, `CloseCallOk` §3.10.4, `R2Ok`
§3.8.3, `LossRecoveryOk` RFC 5681 §4.3, `RttPerRttOk` RFC 6298 §3, and user
timeout expiry RFC 9293 §3.10.8). With `cookie` the RTT rule is
`PendingRttSamplesOkWith`: a cookie <SYN,ACK> owes no sample. -/
def NoPendingEndpointObligations (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message))
    (reopened : Bool := false) (cookie : Bool := false) : Prop :=
  (∀ i x m, tr[i]? = some (.received x m) → x.d.action = .reset → i + 1 < tr.length) ∧
  (∀ i t c, tr[i]? = some (.wire (.closed t c)) →
    (c = .finished ∨ c = .timeWaitDone ∨ c = .handOff) →
    i + 1 < tr.length) ∧
  (∀ i x m, tr[i]? = some (.received x m) → x.d.action = .process →
    let p := proj (tr.take i)
    phase a (p ++ [.received x]) = .synchronized → (peerFinSeq a p).isNone = true →
    let consumed := (receivedStream (tr.take i)).length
    ∀ uOff, rxUrgentOffset a p x = some uOff → consumed < uOff →
    (match rcvUpOffset a p with
     | none => true
     | some v => decide (v ≤ consumed) || decide (v < uOff)) = true →
    ∃ k t n, i < k ∧ k < reactionEnd tr i ∧ tr[k]? = some (.report t (.urgent n)) ∧
      n = uOff - consumed) ∧
  (∀ i t e, tr[i]? = some (.icmp t e) → e.soft = true →
    e.seqInFlight a (proj (tr.take i)) = true → reportsOn cfg (tr.take i) = true →
    i + 1 < tr.length) ∧
  (∀ i t, tr[i]? = some (.user t .close) →
    connectionLive a (tr.take i) reopened = true →
    (phase a (proj (tr.take i)) = .start ∨ phase a (proj (tr.take i)) = .synSent) →
    i + 1 < tr.length ∧ (0 < queued a (tr.take i) → i + 2 < tr.length)) ∧
  (∀ i t, tr[i]? = some (.timerExpired t) →
    ∀ y, earliestRtoPosition a (tr.take i) = some y →
    ∀ r2, (thresholds cfg a (tr.take i) y).2 = some r2 → r2ReachedAtTimeout a (tr.take i) y t r2 = true →
    probesAnswered a (proj (tr.take i)) = false →
    i + 1 < tr.length) ∧
  (∀ i t y, tr[i]? = some (.lossDetected t y) →
    (lossEpisode a (tr.take i)).1 = none →
    ∃ k t' c, i < k ∧ k < reactionEnd tr i ∧ tr[k]? = some (.congestion t' c) ∧
      c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a (proj (tr.take i))) c.smss) ∧
  (∀ i x m, tr[i]? = some (.received x m) →
    repairs a (tr.take i) x = true →
    ∃ k t c, i < k ∧ k < reactionEnd tr i ∧ tr[k]? = some (.congestion t c) ∧
      c.cwnd ≤ c.ssthresh) ∧
  (∀ i t y, tr[i]? = some (.lossDetected t y) →
    let p := proj (tr.take i)
    let ep := lossEpisode a (tr.take i)
    ((ep.1.isSome ∧ 1 < sendCount a p y) ∨
      (ep.1.isNone ∧ ∃ w, ep.2 = some w ∧ le32 w.start y = true ∧ lt32 y w.windowEnd = true)) →
    ∃ k t' c pc, i < k ∧ k < reactionEnd tr i ∧ tr[k]? = some (.congestion t' c) ∧
      congestionNow (tr.take i) = some pc ∧
      (c.cwnd < pc.cwnd ∨ pc.cwnd ≤ c.smss) ∧ (c.ssthresh < pc.ssthresh ∨ pc.ssthresh ≤ 2 * c.smss) ∧
      c.cwnd ≤ (if cubicOn (tr.take i) then c.ssthresh else max (pc.cwnd / 2) c.smss) ∧
      c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a p) c.smss) ∧
  PendingRttSamplesOkWith cookie a tr ∧
  (∀ i t, tr[i]? = some (.timerExpired t) →
    userTimeoutExpiredAt a (tr.take i) t = true →
    i + 2 < tr.length) ∧
  (∀ i t, tr[i]? = some (.wire (.closed t .timeout)) →
    userTimeoutExpiredAt a (tr.take i) t = true →
    ∃ k t', tr[k]? = some (.report t' .userTimeout) ∧
      (inResponse tr i k = true ∨
        ∃ j te, j < i ∧ tr[j]? = some (.timerExpired te) ∧
          inResponse tr j i = true ∧ inResponse tr j k = true))

/-- A complete endpoint log, with nothing left to do: correct, its protocol
log finished (`TcpProtoSpec.ValidFinishedTrace`), no mandatory end-of-log
report or deletion left pending (`NoPendingEndpointObligations`), the
application's CLOSE and ABORT carried out, every expiry of the retransmission
timer answered, and the SYN of an active OPEN sent (`ActiveOpenSentOk`). -/
def EndpointFinished {Secret : Type} (cfgOf : Secret → LocalConfig)
    (secret : Secret) (net : Network) (tolPpm : Nat) (cfg : EndpointConfig)
    (a : Agreed) (tr : List (Entry Message)) (reopened : Bool := false)
    (staleOffer : Nat → List (Option Bool) := fun _ => [])
    (handedOff : Bool := false) (cookie : Bool := false) : Prop :=
  EndpointTrace cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie ∧
  ValidFinishedTrace cfgOf secret net tolPpm a (proj tr) ∧
  NoPendingEndpointObligations cfg a tr reopened cookie ∧
  (tr.any Entry.closeCall = true → (ourFinSeq (proj tr)).isSome = true ∨ ended (proj tr) = true) ∧
  (tr.any Entry.abortCall = true → ended (proj tr) = true) ∧
  RetransmittedOnExpiry a tr ∧ ActiveOpenSentOk net a tr

/-! ## Recommended behavior -/

/- RFC 6298 §2, verbatim:

  (2.1) Until a round-trip time (RTT) measurement has been made for a
        segment sent between the sender and receiver, the sender SHOULD
        set RTO <- 1 second, though the "backing off" on repeated
        retransmission discussed in (5.5) still applies.

        Note that the previous version of this document used an initial
        RTO of 3 seconds [PA00].  A TCP implementation MAY still use
        this value (or any other value > 1 second).  This change in the
        lower bound on the initial RTO is discussed in further detail
        in Appendix A.
-/

/- RFC 6298 §2, verbatim:

  The above SHOULD be computed using alpha=1/8 and beta=1/4 (as
  suggested in [JK88]).
-/

/- RFC 6298 §2, verbatim:

  (2.4) Whenever RTO is computed, if it is less than 1 second, then the
        RTO SHOULD be rounded up to 1 second.
-/

/- RFC 9293 §3.8.3, verbatim:

  The value of R1 SHOULD correspond to at least 3 retransmissions, at
  the current RTO (SHLD-10).  The value of R2 SHOULD correspond to at
  least 100 seconds (SHLD-11).
-/

/- RFC 9293 §3.8.6.2.1, verbatim:

  Here Fs is a fraction whose recommended value is 1/2.  The override
  timeout should be in the range 0.1 - 1.0 seconds.  It may be
  convenient to combine this timer with the timer used to probe zero
  windows (Section 3.8.6.1).
-/

/- RFC 9293 §3.8.6.1, verbatim:

  The transmitting host SHOULD send the first zero-window probe when a
  zero window has existed for the retransmission timeout period (SHLD-
  29) (Section 3.8.1), and SHOULD increase exponentially the interval
  between successive probes (SHLD-30).
-/

/-- RFC 6298 §2 (2.1): "Until a round-trip time (RTT) measurement has been made
for a segment sent between the sender and receiver, the sender SHOULD set
RTO <- 1 second"; "A TCP implementation MAY still use this value (or any
other value > 1 second)". (2.3): "The above SHOULD be computed using
alpha=1/8 and beta=1/4". (2.4): "Whenever RTO is computed, if it is less than
1 second, then the RTO SHOULD be rounded up to 1 second." (RFC 6298 §2) "The
value of R1 SHOULD correspond to at least 3 retransmissions, at the current
RTO (SHLD-10). The value of R2 SHOULD correspond to at least 100 seconds
(SHLD-11)." (RFC 9293 §3.8.3) "The override timeout should be in the range 0.1
- 1.0 seconds." (RFC 9293 §3.8.6.2.1) "SHOULD increase exponentially the interval
between successive probes (SHLD-30)" (RFC 9293 §3.8.6.1). -/
def EndpointConfig.Recommended (c : EndpointConfig) : Prop :=
  c.rto.alpha = 1 / 8 ∧ c.rto.beta = 1 / 4 ∧ 1000 ≤ c.rto.initial ∧ 1000 ≤ c.rto.floor ∧
  (∀ n, c.r1 = .count n → 4 ≤ n) ∧ (∀ n, c.r1Syn = .count n → 4 ≤ n) ∧
  100 ≤ c.overrideMs ∧ c.overrideMs ≤ 1000 ∧ 1 < c.probeBackoff

/- RFC 9293 §3.8.3, verbatim:

  The value of R1 SHOULD correspond to at least 3 retransmissions, at
  the current RTO (SHLD-10).  The value of R2 SHOULD correspond to at
  least 100 seconds (SHLD-11).
-/

/-- R2 is at least 100 seconds (SHLD-11) and R1 at least 3 retransmissions
(SHLD-10), as the deletion shows: a timeout close for R2, in the response to
an expiry of the timer (`inResponse`), comes at least 100 seconds after the
segment's first transmission. -/
def R2LongOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i t, tr[i]? = some (.wire (.closed t .timeout)) →
    ∀ j te, inResponse tr j i = true → tr[j]? = some (.timerExpired te) →
    let q := tr.take (j + 1)
    ∀ y f, earliestOutstanding a (proj q) = some y →
      (transmissions a q y).2 = some f → userTimeoutNow q = none →
      f + 100000 ≤ t

/- RFC 6298 §5, verbatim:

  The following is the RECOMMENDED algorithm for managing the
  retransmission timer:

  (5.1) Every time a packet containing data is sent (including a
        retransmission), if the timer is not running, start it running
        so that it will expire after RTO seconds (for the current value
        of RTO).

  (5.2) When all outstanding data has been acknowledged, turn off the
        retransmission timer.

  (5.3) When an ACK is received that acknowledges new data, restart the
        retransmission timer so that it will expire after RTO seconds
        (for the current value of RTO).

  When the retransmission timer expires, do the following:

  (5.4) Retransmit the earliest segment that has not been acknowledged
        by the TCP receiver.

  (5.5) The host MUST set RTO <- RTO * 2 ("back off the timer").  The
        maximum value discussed in (2.5) above may be used to provide
        an upper bound to this doubling operation.

  (5.6) Start the retransmission timer, such that it expires after RTO
        seconds (for the value of RTO after the doubling operation
        outlined in 5.5).
-/

/-- RFC 6298 §5 (5.1-5.4), "the RECOMMENDED algorithm for managing the
retransmission timer", together with RFC 3168 §6.1.2's `cwnd = 1*SMSS` ECN-Echo
timer backoff: the timer expires either (a) with data outstanding, at least one
current RTO after it was last started on a non-empty segment (`0 < segLen`),
restarted on an advancing ACK (using post-`.rtt` RTO), or backed off on an
earlier expiry; or (b) to pace new data after a processed `ECE = 1` ACK at
`cwnd ≤ smss` (RFC 3168 §6.1.2), at least one current RTO after that ACK. The
first non-empty segment after an expiry starts at `SND.UNA`. -/
def TimerManagedOk (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  (∀ i (t : Nat), tr[i]? = some (.timerExpired t) →
    (earliestRtoPosition a (tr.take i) ≠ none ∧
      ∃ k e, k < i ∧ tr[k]? = some e ∧
        (match e with
         | .sent x _ =>
           streamSend a (proj (tr.take k)) x.seg && decide (0 < x.seg.segLen) &&
           earliestRtoPosition a (tr.take k) == none
         | .lowerDeferred .. => earliestRtoPosition a (tr.take k) == none
         | .received x _ => acksNew a (proj (tr.take k)) x
         | .timerExpired _ => true
         | _ => false) = true ∧
        (∀ j, k < j → j < i → ∀ e', tr[j]? = some e' →
          (match e' with
           | .sent x _ =>
             streamSend a (proj (tr.take j)) x.seg && decide (0 < x.seg.segLen) &&
             earliestRtoPosition a (tr.take j) == none
           | .lowerDeferred .. => earliestRtoPosition a (tr.take j) == none
           | .received x _ => acksNew a (proj (tr.take j)) x
           | .timerExpired _ => true
           | _ => false) = false) ∧
        (e.time : Rat) + rtoAtReaction p a tr k ≤ (t : Rat)) ∨
    (∃ k x m c, k < i ∧ tr[k]? = some (.received x m) ∧
      x.d.action = .process ∧ x.seg.header.flags.ece = true ∧
      ecnMayMark (proj (tr.take k)) = true ∧
      congestionNow (tr.take k) = some c ∧ c.cwnd ≤ c.smss ∧
      (∀ j, k < j → j < i → ∀ e', tr[j]? = some e' →
        (match e' with
         | .timerExpired _ => False
         | .sent s _ => newOctets a (proj (tr.take j)) s.seg = 0
         | .received r _ => acksNew a (proj (tr.take j)) r = false
         | _ => True)) ∧
      (x.t : Rat) + rtoAtReaction p a tr k ≤ (t : Rat))) ∧
  (∀ i j t x m, i < j → tr[i]? = some (.timerExpired t) → tr[j]? = some (.sent x m) →
    streamSend a (proj (tr.take j)) x.seg = true → 0 < x.seg.segLen →
    (∀ k, i < k → k < j → ∀ y n, tr[k]? = some (.sent y n) →
      streamSend a (proj (tr.take k)) y.seg = false ∨ y.seg.segLen = 0) →
    x.seg.header.seq = (sndState a (proj (tr.take j))).una)

/- RFC 9293 §3.7.4, verbatim:

  If there is unacknowledged data (i.e., SND.NXT > SND.UNA), then the
  sending TCP endpoint buffers all user data (regardless of the PSH
  bit) until the outstanding data has been acknowledged or until the
  TCP endpoint can send a full-sized segment (Eff.snd.MSS bytes).

  A TCP implementation SHOULD implement the Nagle algorithm to coalesce
  short segments (SHLD-7).  However, there MUST be a way for an
  application to disable the Nagle algorithm on an individual
  connection (MUST-17).  In all cases, sending data is also subject to
-/

/- RFC 9293 §3.8.6.2.1, verbatim:

  3.8.6.2.1.  Sender's Algorithm -- When to Send Data

     A TCP implementation MUST include a SWS avoidance algorithm in the
     sender (MUST-38).

     The Nagle algorithm from Section 3.7.4 additionally describes how to
     coalesce short segments.

     The sender's SWS avoidance algorithm is more difficult than the
     receiver's because the sender does not know (directly) the receiver's
     total buffer space (RCV.BUFF).  An approach that has been found to
     work well is for the sender to calculate Max(SND.WND), which is the
     maximum send window it has seen so far on the connection, and to use
     this value as an estimate of RCV.BUFF.  Unfortunately, this can only
     be an estimate; the receiver may at any time reduce the size of
     RCV.BUFF.  To avoid a resulting deadlock, it is necessary to have a
     timeout to force transmission of data, overriding the SWS avoidance
     algorithm.  In practice, this timeout should seldom occur.

     The "usable window" is:

        U = SND.UNA + SND.WND - SND.NXT

     i.e., the offered window less the amount of data sent but not
     acknowledged.  If D is the amount of data queued in the sending TCP
     endpoint but not yet sent, then the following set of rules is
     recommended.

     Send data:

     (1)  if a maximum-sized segment can be sent, i.e., if:

             min(D,U) >= Eff.snd.MSS;

     (2)  or if the data is pushed and all queued data can be sent now,
          i.e., if:

             [SND.NXT = SND.UNA and] PUSHed and D <= U

          (the bracketed condition is imposed by the Nagle algorithm);

     (3)  or if at least a fraction Fs of the maximum window can be sent,
          i.e., if:

             [SND.NXT = SND.UNA and]

                min(D,U) >= Fs * Max(SND.WND);

     (4)  or if the override timeout occurs.

     Here Fs is a fraction whose recommended value is 1/2.  The override
     timeout should be in the range 0.1 - 1.0 seconds.  It may be
     convenient to combine this timer with the timer used to probe zero
     windows (Section 3.8.6.1).
-/

/-- Eff.snd.MSS for the segment `x` sent with the IP fields `m` after the
endpoint log `tr` (RFC 9293 §3.7.1: "Eff.snd.MSS = min(SendMSS+20, MMS_S) -
TCPhdrsize - IPoptionsize"): SendMSS in force (`sendMssNow`), MMS_S from the
IP layer (`pathLimit`: "TCP obtains MMS_R and MMS_S from the IP layer"),
the segment's TCP header as sent ("TCPhdrsize is the size of the fixed TCP
header and any options"), and the IP options of its source route
(`sourceRouteOptionSize`). -/
def effSndMssNow (lcfg : LocalConfig) (net : Network) (a : Agreed) (tr : List (Entry Message))
    (x : Tx) (m : SendMore) : Nat :=
  effSndMss (sendMssNow net.version a (proj tr)) (pathLimit (lcfg.pathVersion net.version) (proj tr))
    (4 * x.seg.header.dataOffset) (sourceRouteOptionSize net.version m.sourceRoute)

/-- RCV.USER after `tr` (RFC 9293 §3.8.6.2.2: "RCV.USER octets of this
total may be tied up with data that has been received and acknowledged but
that the user process has not yet consumed"): the octets RCV.NXT advanced
over (`rcvdData`) less those RECEIVE returned (`receivedStream`). -/
def rcvUserNow (a : Agreed) (tr : List (Entry Message)) : Nat :=
  rcvdData a (proj tr) - (receivedStream tr).length

/-- Sender SWS avoidance and the Nagle algorithm (RFC 9293 §§3.7.4,
3.8.6.2.1).

§3.7.4: "If there is unacknowledged data (i.e., SND.NXT > SND.UNA), then the
sending TCP endpoint buffers all user data (regardless of the PSH bit)
until the outstanding data has been acknowledged or until the TCP endpoint
can send a full-sized segment (Eff.snd.MSS bytes). A TCP implementation
SHOULD implement the Nagle algorithm to coalesce short segments (SHLD-7)."

§3.8.6.2.1: "A TCP implementation MUST include a SWS avoidance algorithm in
the sender (MUST-38)." "The "usable window" is: U = SND.UNA + SND.WND -
SND.NXT ... If D is the amount of data queued in the sending TCP endpoint
but not yet sent, then the following set of rules is recommended. Send
data: (1) if a maximum-sized segment can be sent, i.e., if: min(D,U) >=
Eff.snd.MSS; (2) or if the data is pushed and all queued data can be sent
now, i.e., if: [SND.NXT = SND.UNA and] PUSHed and D <= U (the bracketed
condition is imposed by the Nagle algorithm); (3) or if at least a fraction
Fs of the maximum window can be sent, i.e., if: [SND.NXT = SND.UNA and]
min(D,U) >= Fs * Max(SND.WND); (4) or if the override timeout occurs."

A segment carrying new data, other than a zero-window probe, goes out under
one of the four rules, the brackets applying while Nagle is on. The
override timeout occurs once the oldest queued octet has waited for it.
Eff.snd.MSS is the connection's (`effSndMssNow`): SendMSS, MMS_S from the IP
layer and the segment's real headers, never a size the segment reports. -/
def SenderSwsOk (lcfg : LocalConfig) (cfg : EndpointConfig) (net : Network) (a : Agreed)
    (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x m =>
      let p := proj pe.1
      let st := sndState a p
      0 < newOctets a p x.seg → isProbe a p x.seg = false →
      let u : Int := match peerAckWindow a p with
        | some (_, w) => (w : Int) - ((st.nxt - st.una).toNat : Int)
        | none => 0
      let d : Int := queued a pe.1
      let mss : Int := effSndMssNow lcfg net a pe.1 x m
      let bracket : Bool := !nagleOn cfg pe.1 || st.una == st.nxt
      let pushed : Bool := !cfg.pushFlags ||
        (lastCall pe.1 fun | .send _ _ push => some push | _ => none).getD false
      let oldest : Option Nat := ((prefixes pe.1).foldl (fun acc q => match q.2 with
          | .user t (.send d _ _) => if written q.1 ≤ sentNew a pe.1 ∧ sentNew a pe.1 < written q.1 + d.length
              then some t else acc
          | _ => acc) none)
      min d u ≥ mss ∨
      (bracket = true ∧ pushed = true ∧ d ≤ u) ∨
      (bracket = true ∧ ((min d u : Int) : Rat) ≥ cfg.sendFraction * (st.maxWnd : Rat)) ∨
      (∃ t0, oldest = some t0 ∧ t0 + cfg.overrideMs ≤ x.t)
    | _ => True

/- RFC 9293 §3.8.6.2.2, verbatim:

  3.8.6.2.2.  Receiver's Algorithm -- When to Send a Window Update

     A TCP implementation MUST include a SWS avoidance algorithm in the
     receiver (MUST-39).

     The receiver's SWS avoidance algorithm determines when the right
     window edge may be advanced; this is customarily known as "updating
     the window".  This algorithm combines with the delayed ACK algorithm
     (Section 3.8.6.3) to determine when an ACK segment containing the
     current window will really be sent to the receiver.

     The solution to receiver SWS is to avoid advancing the right window
     edge RCV.NXT+RCV.WND in small increments, even if data is received
     from the network in small segments.

     Suppose the total receive buffer space is RCV.BUFF.  At any given
     moment, RCV.USER octets of this total may be tied up with data that
     has been received and acknowledged but that the user process has not
     yet consumed.  When the connection is quiescent, RCV.WND = RCV.BUFF
     and RCV.USER = 0.

     Keeping the right window edge fixed as data arrives and is
     acknowledged requires that the receiver offer less than its full
     buffer space, i.e., the receiver must specify a RCV.WND that keeps
     RCV.NXT+RCV.WND constant as RCV.NXT increases.  Thus, the total
     buffer space RCV.BUFF is generally divided into three parts:

                    |<------- RCV.BUFF ---------------->|
                         1             2            3
                ----|---------|------------------|------|----
                           RCV.NXT               ^
                                              (Fixed)

                1 - RCV.USER =  data received but not yet consumed;
                2 - RCV.WND =   space advertised to sender;
                3 - Reduction = space available but not yet
                                advertised.

     The suggested SWS avoidance algorithm for the receiver is to keep
     RCV.NXT+RCV.WND fixed until the reduction satisfies:

                  RCV.BUFF - RCV.USER - RCV.WND  >=

                         min( Fr * RCV.BUFF, Eff.snd.MSS )

     where Fr is a fraction whose recommended value is 1/2, and
     Eff.snd.MSS is the effective send MSS for the connection (see
     Section 3.7.1).  When the inequality is satisfied, RCV.WND is set to
     RCV.BUFF-RCV.USER.

     Note that the general effect of this algorithm is to advance RCV.WND
     in increments of Eff.snd.MSS (for realistic receive buffers:
     Eff.snd.MSS < RCV.BUFF/2).  Note also that the receiver must use its
     own Eff.snd.MSS, making the assumption that it is the same as the
     sender's.
-/

/-- Receiver SWS avoidance (RFC 9293 §3.8.6.2.2): "A TCP implementation MUST
include a SWS avoidance algorithm in the receiver (MUST-39)." "The
suggested SWS avoidance algorithm for the receiver is to keep
RCV.NXT+RCV.WND fixed until the reduction satisfies: RCV.BUFF - RCV.USER -
RCV.WND >= min( Fr * RCV.BUFF, Eff.snd.MSS ) where Fr is a fraction whose
recommended value is 1/2, and Eff.snd.MSS is the effective send MSS for the
connection (see Section 3.7.1). When the inequality is satisfied, RCV.WND is
set to RCV.BUFF-RCV.USER."

A sent <ACK> whose right edge RCV.NXT+RCV.WND lies beyond the edge of the
previous one moves it only when the reduction, against the window that
kept the edge fixed, met the inequality, and then offers RCV.BUFF-RCV.USER.
RCV.BUFF is the configured buffer (`LocalConfig.rcvBuff`), RCV.USER the
octets received and not yet returned by RECEIVE (`rcvUserNow`), and
Eff.snd.MSS the connection's (`effSndMssNow`); none is a value the segment
reports. -/
def ReceiverSwsOk (lcfg : LocalConfig) (cfg : EndpointConfig) (net : Network) (a : Agreed)
    (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x m =>
      let p := proj pe.1
      x.seg.header.flags.ack = true → x.seg.header.flags.syn = false → x.seg.header.flags.rst = false →
      let prev := ((txs p).filter fun t =>
        t.seg.header.flags.ack && !t.seg.header.flags.syn && !t.seg.header.flags.rst).getLast?
      ∀ t, prev = some t →
        let e0 := t.seg.header.ack + UInt32.ofNat t.loc.rcvWnd
        let e := x.seg.header.ack + UInt32.ofNat x.loc.rcvWnd
        lt32 e0 e = true →
        let kept := (e0 - x.seg.header.ack).toNat
        let mss := effSndMssNow lcfg net a pe.1 x m
        let user := rcvUserNow a pe.1
        (((lcfg.rcvBuff - user - kept : Nat) : Rat) ≥ min (cfg.receiveFraction * (lcfg.rcvBuff : Rat)) (mss : Rat)) ∧
        x.loc.rcvWnd = lcfg.rcvBuff - user
    | _ => True

/- RFC 9293 §3.8.6.1, verbatim:

  The transmitting host SHOULD send the first zero-window probe when a
  zero window has existed for the retransmission timeout period (SHLD-
  29) (Section 3.8.1), and SHOULD increase exponentially the interval
  between successive probes (SHLD-30).
-/

/-- The time the peer's window last became zero, while it still is. -/
def zeroSince (a : Agreed) (p : List Event) : Option Nat :=
  (withPrefix p).foldl (fun z pe =>
    match peerAckWindow a (pe.1 ++ [pe.2]) with
    | some (_, 0) => z.or (some pe.2.time)
    | _ => none) none

/- RFC 9293 §3.8.6.1, verbatim:

  The transmitting host SHOULD send the first zero-window probe when a
  zero window has existed for the retransmission timeout period (SHLD-
  29) (Section 3.8.1), and SHOULD increase exponentially the interval
  between successive probes (SHLD-30).
-/

/-- Zero-window probe timing (RFC 9293 §3.8.6.1): "The transmitting host
SHOULD send the first zero-window probe when a zero window has existed for
the retransmission timeout period (SHLD-29) (Section 3.8.1), and SHOULD
increase exponentially the interval between successive probes (SHLD-30)."
The first probe after the window closed comes at least one RTO after it
closed; each later interval is at least `probeBackoff` times the last. -/
def ProbeTimingOk (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x _ =>
      let p := proj pe.1
      isProbe a p x.seg = true →
      ∀ z, zeroSince a p = some z →
        let probes := ((txs p).filter fun t => decide (z ≤ t.t) && !t.seg.data.isEmpty).map (·.t)
        match probes.reverse with
        | [] => (z : Rat) + (rtoAfter cfg.rto a pe.1).rto ≤ x.t
        | [_] => True
        | last :: before :: _ => cfg.probeBackoff * ((last - before : Nat) : Rat) ≤ ((x.t - last : Nat) : Rat)
    | _ => True

/-- The time the effective window (`effectiveWindow`: SND.UNA to the
last adopted edge) last became zero, while it still is. -/
def zeroSinceEff (a : Agreed) (p : List Event) : Option Nat :=
  (withPrefix p).foldl (fun z pe =>
    if adoptedZero a (pe.1 ++ [pe.2]) then z.or (some pe.2.time) else none) none

/-- Zero-window probe timing (RFC 9293 §3.8.6.1, SHLD-29, SHLD-30) stated on
the effective window: the counterpart of `ProbeTimingOk` for the probes
`OfferedEdgeOk` admits past the highest offered edge (`isEffProbe`). The
first such probe after the effective window closed comes at least one RTO
after it closed; each later interval is at least `probeBackoff` times the
last. `ProbeTimingOk` stays as is, on the literal window. -/
def ProbeTimingEffOk (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x _ =>
      let p := proj pe.1
      isEffProbe a p x.seg = true →
      ∀ z, zeroSinceEff a p = some z →
        let probes := ((txs p).filter fun t => decide (z ≤ t.t) && !t.seg.data.isEmpty).map (·.t)
        match probes.reverse with
        | [] => (z : Rat) + (rtoAfter cfg.rto a pe.1).rto ≤ x.t
        | [_] => True
        | last :: before :: _ => cfg.probeBackoff * ((last - before : Nat) : Rat) ≤ ((x.t - last : Nat) : Rat)
    | _ => True

/- RFC 9293 §3.8.4, verbatim:

  An implementation SHOULD send a keep-alive segment with no data
  (SHLD-12); however, it MAY be configurable to send a keep-alive
  segment containing one garbage octet (MAY-6), for compatibility with
  erroneous TCP implementations.
-/

/-- RFC 9293 §3.8.4: "An implementation SHOULD send a keep-alive segment
with no data (SHLD-12); however, it MAY be configurable to send a
keep-alive segment containing one garbage octet (MAY-6)". -/
def KeepAliveEmptyOk (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x _ => keepAliveForm (sndState a (proj pe.1)) x.seg = true → cfg.keepAliveOctet = false →
        x.seg.data = []
    | _ => True

/- RFC 9293 §3.8.3, verbatim:

  (e)  TCP implementations SHOULD inform the application of the
       delivery problem (unless such information has been disabled by
       the application; see the "Asynchronous Reports" section
       (Section 3.9.1.8)), when R1 is reached and before R2 (SHLD-9).
       This will allow a remote login application program to inform the
       user, for example.
-/

/-- RFC 9293 §3.8.3: "TCP implementations SHOULD inform the application of
the delivery problem (unless such information has been disabled by the
application; see the "Asynchronous Reports" section (Section 3.9.1.8)),
when R1 is reached and before R2 (SHLD-9)." With `R1Ok` (MUST-47) the
report comes before the next transmission; here it comes before an R2
retransmission-timeout close (when R2 was reached at the preceding expiry,
whether or not a longer user timeout was also configured). -/
def DeliveryReportOk (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i t, tr[i]? = some (.wire (.closed t .timeout)) →
    ∀ j te, inResponse tr j i = true → tr[j]? = some (.timerExpired te) →
    let q := tr.take (j + 1)
    ∀ y, earliestRtoPosition a q = some y →
    ∀ r2, (thresholds cfg a q y).2 = some r2 →
    reached a q y te r2 = true →
    reportsOn cfg (tr.take i) = true →
    ∃ k t', k < i ∧ tr[k]? = some (.report t' .excessiveRetransmission)

/- RFC 5681 §3.2, verbatim:

  The TCP sender SHOULD use the "fast retransmit" algorithm to detect
  and repair loss, based on incoming duplicate ACKs.  The fast
  retransmit algorithm uses the arrival of 3 duplicate ACKs (as defined
  in section 2, without any intervening ACKs which move SND.UNA) as an
  indication that a segment has been lost.  After receiving 3 duplicate
  ACKs, TCP performs a retransmission of what appears to be the missing
  segment, without waiting for the retransmission timer to expire.
-/

/- RFC 5681 §3.2, verbatim:

  2.  When the third duplicate ACK is received, a TCP MUST set ssthresh
      to no more than the value given in equation (4).  When [RFC3042]
      is in use, additional data sent in limited transmit MUST NOT be
      included in this calculation.

  3.  The lost segment starting at SND.UNA MUST be retransmitted and
      cwnd set to ssthresh plus 3*SMSS.  This artificially "inflates"
      the congestion window by the number of segments (three) that have
      left the network and which the receiver has buffered.
-/

/-- RFC 5681 §3.2: "The TCP sender SHOULD use the "fast retransmit"
algorithm to detect and repair loss, based on incoming duplicate ACKs."
Steps 2 and 3: an eligible third duplicate ACK is followed in its immediate
reaction burst by a congestion record, and the next segment with data
retransmits from SND.UNA. -/
def FastRetransmitUsedOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i x m, tr[i]? = some (.received x m) → entersFastRecovery a (tr.take i) x = true →
    reactionEnd tr i < tr.length →
    (∃ k t c, i < k ∧ k < reactionEnd tr i ∧ tr[k]? = some (.congestion t c)) ∧
    ∀ j s n, i < j → tr[j]? = some (.sent s n) → s.seg.data ≠ [] →
      (∀ k, i < k → k < j → ∀ y o, tr[k]? = some (.sent y o) → y.seg.data = []) →
      s.seg.firstDataSeq = (sndState a (proj (tr.take j))).una

/- RFC 5681 §4.1, verbatim:

  For the purposes of this standard, we define RW = min(IW,cwnd).

  Using the last time a segment was received to determine whether or
  not to decrease cwnd can fail to deflate cwnd in the common case of
  persistent HTTP connections [HTH98].  In this case, a Web server
  receives a request before transmitting data to the Web client.  The
  reception of the request makes the test for an idle connection fail,
  and allows the TCP to begin transmission with a possibly
  inappropriately large cwnd.

  Therefore, a TCP SHOULD set cwnd to no more than RW before beginning
  transmission if the TCP has not sent data in an interval exceeding
  the retransmission timeout.
-/

/-- RFC 5681 §4.1: "a TCP SHOULD set cwnd to no more than RW before
beginning transmission if the TCP has not sent data in an interval
exceeding the retransmission timeout"; "For the purposes of this standard,
we define RW = min(IW,cwnd)." -/
def IdleRestartOk (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x _ =>
      x.seg.data ≠ [] → streamSend a (proj pe.1) x.seg = true →
      ∀ t0, ((txs (proj pe.1)).filter (fun t => !t.seg.data.isEmpty)).getLast?.map (·.t) = some t0 →
        (t0 : Rat) + (rtoAfter p a pe.1).rto < x.t →
        ∀ c, congestionNow pe.1 = some c → c.cwnd ≤ initialWindow c.smss
    | _ => True

/- RFC 6191 §2, verbatim:

  The "last sequence number seen on the previous incarnation of the
  connection (for the same direction of the data transfer)" refers
  to the last sequence number used by the previous incarnation of
  the connection (for the same direction of the data transfer), and
  not to the last value seen in the Sequence Number field of the
  corresponding segments.  That is, it refers to the sequence number
  corresponding to the FIN flag of the previous incarnation of the
  connection, for that direction of the data transfer.
-/

/- RFC 6191 §2, verbatim:

  Processing of SYN segments received for connections in the TIME-WAIT
  state SHOULD occur as follows:

  o  If the previous incarnation of the connection used Timestamps,
     then:

     *  If TCP Timestamps would be enabled for the new incarnation of
        the connection, and the timestamp contained in the incoming SYN
        segment is greater than the last timestamp seen on the previous
        incarnation of the connection (for that direction of the data
        transfer), honor the connection request (creating a connection
        in the SYN-RECEIVED state).

     *  If TCP Timestamps would be enabled for the new incarnation of
        the connection, the timestamp contained in the incoming SYN
        segment is equal to the last timestamp seen on the previous
        incarnation of the connection (for that direction of the data
        transfer), and the Sequence Number of the incoming SYN segment
        is greater than the last sequence number seen on the previous
        incarnation of the connection (for that direction of the data
        transfer), honor the connection request (creating a connection
        in the SYN-RECEIVED state).

     *  If TCP Timestamps would not be enabled for the new incarnation
        of the connection, but the Sequence Number of the incoming SYN
        segment is greater than the last sequence number seen on the
        previous incarnation of the connection (for the same direction
        of the data transfer), honor the connection request (creating a
        connection in the SYN-RECEIVED state).

     *  Otherwise, silently drop the incoming SYN segment, thus leaving
        the previous incarnation of the connection in the TIME-WAIT
        state.

  o  If the previous incarnation of the connection did not use
     Timestamps, then:

     *  If TCP Timestamps would be enabled for the new incarnation of
        the connection, honor the incoming connection request (creating
        a connection in the SYN-RECEIVED state).

     *  If TCP Timestamps would not be enabled for the new incarnation
        of the connection, but the Sequence Number of the incoming SYN
        segment is greater than the last sequence number seen on the
        previous incarnation of the connection (for the same direction
        of the data transfer), honor the incoming connection request
        (creating a connection in the SYN-RECEIVED state).

     *  Otherwise, silently drop the incoming SYN segment, thus leaving
        the previous incarnation of the connection in the TIME-WAIT
        state.

  Note:

     In the above explanation, the phrase "TCP Timestamps would be
     enabled for the new incarnation for the connection" means that the
     incoming SYN segment contains a TCP Timestamps option (i.e., the
     client has enabled TCP Timestamps), and that the SYN/ACK segment
     that would be sent in response to it would also contain a
     Timestamps option (i.e., the server has enabled TCP Timestamps).
     In such a scenario, TCP Timestamps would be enabled for the new
     incarnation of the connection.

     The "last sequence number seen on the previous incarnation of the
     connection (for the same direction of the data transfer)" refers
     to the last sequence number used by the previous incarnation of
     the connection (for the same direction of the data transfer), and
     not to the last value seen in the Sequence Number field of the
     corresponding segments.  That is, it refers to the sequence number
     corresponding to the FIN flag of the previous incarnation of the
     connection, for that direction of the data transfer.
-/

/-- RFC 6191 §2: "Processing of SYN segments received for connections in the
TIME-WAIT state SHOULD occur as follows: o If the previous incarnation of
the connection used Timestamps, then: * If TCP Timestamps would be enabled
for the new incarnation of the connection, and the timestamp contained in
the incoming SYN segment is greater than the last timestamp seen on the
previous incarnation of the connection (for that direction of the data
transfer), honor the connection request (creating a connection in the
SYN-RECEIVED state). * If TCP Timestamps would be enabled for the new
incarnation of the connection, the timestamp contained in the incoming SYN
segment is equal to the last timestamp seen on the previous incarnation of
the connection (for that direction of the data transfer), and the Sequence
Number of the incoming SYN segment is greater than the last sequence number
seen on the previous incarnation of the connection (for that direction of
the data transfer), honor the connection request (creating a connection in
the SYN-RECEIVED state). * If TCP Timestamps would not be enabled for the
new incarnation of the connection, but the Sequence Number of the incoming
SYN segment is greater than the last sequence number seen on the previous
incarnation of the connection (for the same direction of the data
transfer), honor the connection request (creating a connection in the
SYN-RECEIVED state). * Otherwise, silently drop the incoming SYN segment,
thus leaving the previous incarnation of the connection in the TIME-WAIT
state. o If the previous incarnation of the connection did not use
Timestamps, then: * If TCP Timestamps would be enabled for the new
incarnation of the connection, honor the incoming connection request
(creating a connection in the SYN-RECEIVED state). * If TCP Timestamps
would not be enabled for the new incarnation of the connection, but the
Sequence Number of the incoming SYN segment is greater than the last
sequence number seen on the previous incarnation of the connection (for
the same direction of the data transfer), honor the incoming connection
request (creating a connection in the SYN-RECEIVED state). * Otherwise,
silently drop the incoming SYN segment, thus leaving the previous
incarnation of the connection in the TIME-WAIT state."

"the phrase "TCP Timestamps would be enabled for the new incarnation for
the connection" means that the incoming SYN segment contains a TCP
Timestamps option ... and that the SYN/ACK segment that would be sent in
response to it would also contain a Timestamps option"; the last sequence
number "refers to the sequence number corresponding to the FIN flag of the
previous incarnation of the connection". Honoring is `RxAction.reopen`
(`TcpProtoSpec.ReopenOk`). A SYN to honor that would leave the new
incarnation no room to send at MMS_S at OPEN (`mmsS`, `noSendRoom`, RFC 9293
§3.7.1) may be answered with a reset instead. -/
def TimeWaitReuseOk (mmsS : Nat) (a : Agreed) (tr : List (Entry Message)) (reopened : Bool := false) :
    Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .received x _ =>
      let p := proj pe.1
      timeWait a p = true → x.seg.isInitialSyn = true → x.seg.header.flags.rst = false →
      let offer := tsOfferSetting a pe.1 reopened
      if rfc6191Honor offer a p x.seg then
        x.d.action = .reopen ∨
          (noSendRoom mmsS (tsUsedWith offer x.seg) x.seg = true ∧ x.d.action = .replyRst)
      else x.d.action = .dropSilent
    | _ => True

/- RFC 9293 §3.4.3, verbatim:

  Hosts that for any reason lose knowledge of the last sequence numbers
  transmitted on each active (i.e., not closed) connection shall delay
  emitting any TCP segments for at least the agreed MSL in the internet
  system that the host is a part of.  In the paragraphs below, an
  explanation for this specification is given.  TCP implementers may
  violate the "quiet time" restriction, but only at the risk of causing
  some old data to be accepted as new or new data rejected as old
  duplicated data by some receivers in the internet system.
-/

/- RFC 9293 §3.4.2, verbatim:

  To be sure that a TCP implementation does not create a segment
  carrying a sequence number that may be duplicated by an old segment
  remaining in the network, the TCP endpoint must keep quiet for an MSL
  before assigning any sequence numbers upon starting up or recovering
  from a situation where memory of sequence numbers in use was lost.
  For this specification the MSL is taken to be 2 minutes.  This is an
  engineering choice, and may be changed if experience indicates it is
  desirable to do so.  Note that if a TCP endpoint is reinitialized in
-/

/-- Quiet time (RFC 9293 §3.4.3): "Hosts that for any reason lose knowledge
of the last sequence numbers transmitted on each active (i.e., not closed)
connection shall delay emitting any TCP segments for at least the agreed
MSL in the internet system that the host is a part of." "TCP implementers
may violate the "quiet time" restriction, but only at the risk of causing
some old data to be accepted as new or new data rejected as old duplicated
data by some receivers in the internet system." -/
def QuietTimeOk (tr : List (Entry Message)) : Prop :=
  ∀ (i j t : Nat) (x : Tx) (m : SendMore), i < j → tr[i]? = some (Entry.memoryLost t) →
    tr[j]? = some (Entry.sent x m) → t + mslMs ≤ x.t

/- RFC 9293 §3.9.1.9, verbatim:

  The application layer MUST be able to specify the Differentiated
  Services field for segments that are sent on a connection (MUST-48).
  The Differentiated Services field includes the 6-bit Differentiated
  Services Codepoint (DSCP) value.  It is not required, but the
  application SHOULD be able to change the Differentiated Services
  field during the connection lifetime (SHLD-21).  TCP implementations
  SHOULD pass the current Differentiated Services field value without
  change to the IP layer, when it sends segments on the connection
  (SHLD-22).
-/

/- RFC 9293 §3.9.2.1, verbatim:

  When a TCP connection is OPENed passively and a packet arrives with a
  completed IP Source Route Option (containing a return route), TCP
  implementations MUST save the return route and use it for all
  segments sent on this connection (MUST-53).  If a different source
  route arrives in a later segment, the later definition SHOULD
  override the earlier one (SHLD-24).
-/

/- RFC 3168 §6.1.2, verbatim:

   The sending TCP SHOULD NOT increase the congestion window in response
   to the receipt of an ECN-Echo ACK packet.
-/

/-- RFC 3168 §6.1.2 (SHOULD NOT): "The sending TCP SHOULD NOT increase the
congestion window in response to the receipt of an ECN-Echo ACK packet." (RFC 3168 §6.1.2)
Exempts RFC 5681 §3.2 step-4 duplicate-ACK inflation during fast recovery,
which is a MUST. -/
def EcnNoIncreaseOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i x m pc, tr[i]? = some (.received x m) → x.d.action = .process →
    x.seg.header.flags.ece = true → established a (proj (tr.take i)) = true →
    ecnMayMark (proj (tr.take i)) = true → congestionNow (tr.take i) = some pc →
    (isDuplicateAck a (proj (tr.take i)) x = true →
      inRecovery a (tr.take i) = false ∧ (lossEpisode a (tr.take i)).1 = none) →
    ∀ k t' c, i < k → k < reactionEnd tr i → tr[k]? = some (.congestion t' c) → c.cwnd ≤ pc.cwnd

/-- IP fields (RFC 9293 §§3.9.1.9, 3.9.2.1): "TCP implementations SHOULD
pass the current Differentiated Services field value without change to the
IP layer, when it sends segments on the connection (SHLD-22)"; "If a
different source route arrives in a later segment, the later definition
SHOULD override the earlier one (SHLD-24)." -/
def IpFieldsRecommendedOk (cfg : EndpointConfig) (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent _ m =>
      m.diffserv = diffservNow cfg pe.1 ∧
      (openedPassively pe.1 = true → userRoute pe.1 = none →
        ∀ r, (returnRoutes pe.1).getLast? = some r → m.sourceRoute = some r)
    | _ => True

/- RFC 9293 §3.9.2.2, verbatim:

  Soft Errors
    For IPv4 ICMP, these include: Destination Unreachable -- codes 0,
    1, 5; Time Exceeded -- codes 0, 1; and Parameter Problem.

    For ICMPv6, these include: Destination Unreachable -- codes 0, 3;
    Time Exceeded -- codes 0, 1; and Parameter Problem -- codes 0, 1,
    2.

    Since these Unreachable messages indicate soft error conditions, a
    TCP implementation MUST NOT abort the connection (MUST-56), and it
    SHOULD make the information available to the application (SHLD-25).

  Hard Errors
    For ICMP these include Destination Unreachable -- codes 2-4.

    These are hard error conditions, so TCP implementations SHOULD
    abort the connection (SHLD-26).  [35] notes that some
    implementations do not abort connections when an ICMP hard error is
    received for a connection that is in any of the synchronized
    states.
-/

/- RFC 5927 §5.2, verbatim:

      This error message indicates that an intermediate node needed to
      fragment a datagram, but the DF (Don't Fragment) bit in the IP
      header was set.  It is considered a "soft error" when TCP
      implements PMTUD, and a "hard error" if TCP does not implement
      PMTUD.
-/

/- RFC 5927 §5.2, verbatim:

   Based on this analysis, most popular TCP implementations treat all
   ICMP "hard errors" received for connections in any of the
   synchronized states (ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2, CLOSE-WAIT,
   CLOSING, LAST-ACK, or TIME-WAIT) as "soft errors".  That is, they do
   not abort the corresponding connection upon receipt of them.
-/

/- RFC 9293 §3.9.1.8, verbatim:

  However, an application program that does not want to receive such
  ERROR_REPORT calls SHOULD be able to effectively disable these calls
  (SHLD-20).
-/

/-- Whether the quoted IPv4 segment was sent asking for path MTU discovery,
no fragmentation (`Tx.dontFragment`; RFC 1191 §3, RFC 5927 §5.2): read from
this connection's own last transmission of the quoted sequence number, since
the carrier hands up no Don't Fragment fact of the quote. -/
def IcmpError.quotedDf {Message : Type} (a : Agreed) (pre : List (Entry Message))
    (e : IcmpError Message) : Bool :=
  !e.ipv6 && match e.quotedSeq with
    | some y => match lastTxOf a pre y with
      | some s => s.dontFragment
      | none => false
    | none => false

/-- Whether Path MTU Discovery (RFC 1191 / RFC 4821) is active on the
connection at prefix `pre` or on the quoted segment `e` (DF bit set on the
quoted IPv4 datagram, or any prior path MTU event on the connection). -/
def pmtudActive {Message : Type} (a : Agreed) (pre : List (Entry Message)) (e : IcmpError Message) : Bool :=
  e.quotedDf a pre || (proj pre).any fun ev => match ev with
    | .pathMtuReduced _ _ | .pathMtuConfirmed _ _ | .pathProbeRequested _ _ _ => true
    | _ => false

/-- ICMP (RFC 9293 §§3.9.1.8, 3.9.2.2; RFC 5927 §§4.1, 5.1, 5.2): soft errors
passing RFC 5927 §4.1 sequence validation (`e.seqInFlight`), when application
reports are enabled (`reportsOn`, SHLD-20), "it SHOULD make the information
available to the application (SHLD-25)" (RFC 9293 §3.9.2.2); hard errors passing sequence
validation (excluding IPv4 Type 3 Code 4 Fragmentation Needed when PMTUD is
active per `pmtudActive`), in non-synchronized opening states (`established = false`,
i.e., SYN-SENT and SYN-RECEIVED), abort the connection (SHLD-26), while in
synchronized states (`established = true`, ESTABLISHED through TIME-WAIT) they
are treated as soft errors per RFC 5927 §5.2 blind-reset protection (reported
when `reportsOn`, never aborting). -/
def IcmpRecommendedOk (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i t e, tr[i]? = some (.icmp t e) → i + 1 < tr.length →
    e.seqInFlight a (proj (tr.take i)) = true →
    (e.soft = true → reportsOn cfg (tr.take i) = true →
      ∃ t', tr[i + 1]? = some (.report t' (.icmp e.ipv6 e.type e.code))) ∧
    (e.hard = true → !(pmtudActive a (tr.take i) e && !e.ipv6 && e.type == 3 && e.code == 4) = true →
      if established a (proj (tr.take i)) = false then
        (∃ t', tr[i + 1]? = some (.wire (.closed t' .abort))) ∨
        (∃ t' passive, tr[i + 1]? = some (.wire (.closed t' (.hardIcmp passive))) ∧
          (passive = false → reportsOn cfg (tr.take i) = true →
            ∃ rt, tr[i + 2]? = some (.report rt (.icmp e.ipv6 e.type e.code)))) ∨
        (∃ x m, tr[i + 1]? = some (.sent x m) ∧ x.seg.header.flags.rst = true)
      else
        (reportsOn cfg (tr.take i) = true →
          ∃ t', tr[i + 1]? = some (.report t' (.icmp e.ipv6 e.type e.code))) ∧
        (∀ t', tr[i + 1]? ≠ some (.wire (.closed t' .abort))) ∧
        (∀ t' passive, tr[i + 1]? ≠ some (.wire (.closed t' (.hardIcmp passive)))))

/- RFC 9293 §3.9.1.8, verbatim:

  However, an application program that does not want to receive such
  ERROR_REPORT calls SHOULD be able to effectively disable these calls
  (SHLD-20).
-/

/-- SHLD-20 (RFC 9293 §3.9.1.8, with the corresponding requirement in
RFC 1122 §4.2.4.1 and summary in §4.2.5): no ERROR_REPORT, the soft-error
reports (an ICMP error,
excessive retransmission), is given while the application has them off
(`reportsOn`). -/
def ErrorReportsOffOk (cfg : EndpointConfig) (tr : List (Entry Message)) : Prop :=
  ∀ i t r, tr[i]? = some (Entry.report t r) →
    (match r with
     | .icmp .. | .excessiveRetransmission => true
     | _ => false) = true →
    reportsOn cfg (tr.take i) = true

/-- A log that follows the MUST rules (`EndpointTrace`), the protocol
spec's SHOULD rules (`TcpProtoSpec.RecommendedTrace`), and the
recommended endpoint rules above. -/
def EndpointRecommended {Secret : Type} (cfgOf : Secret → LocalConfig)
    (secret : Secret) (net : Network) (tolPpm : Nat) (cfg : EndpointConfig)
    (a : Agreed) (tr : List (Entry Message)) (reopened : Bool := false) : Prop :=
  EndpointTrace cfgOf secret net tolPpm cfg a tr reopened ∧
  RecommendedTrace cfgOf secret net tolPpm a (proj tr) ∧
  cfg.Recommended ∧ R2LongOk a tr ∧ TimerManagedOk cfg.rto a tr ∧
  SenderSwsOk (cfgOf secret) cfg net a tr ∧ ReceiverSwsOk (cfgOf secret) cfg net a tr ∧
  ProbeTimingOk cfg a tr ∧
  ProbeTimingEffOk cfg a tr ∧
  KeepAliveEmptyOk cfg a tr ∧ DeliveryReportOk cfg a tr ∧ FastRetransmitUsedOk a tr ∧
  IdleRestartOk cfg.rto a tr ∧ TimeWaitReuseOk ((cfgOf secret).mmsSAtOpen net.version) a tr reopened ∧ QuietTimeOk tr ∧
  EcnNoIncreaseOk a tr ∧ IpFieldsRecommendedOk cfg tr ∧ IcmpRecommendedOk cfg a tr ∧
  MssFromSmallestMtuOk net tr ∧ ErrorReportsOffOk cfg tr

end TcpProtoSpec
