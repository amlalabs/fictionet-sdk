import AddressesRoutes
import TcpProtoSpec

namespace TcpProtoSpec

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
  /-- "error: connection illegal for this process" (§3.10.1): an active OPEN
  from local port 0, which no process has. -/
  | connectionIllegal
  /-- "any outstanding RECEIVEs and SEND should receive "reset" responses"
  (§3.10.7.4): a RECEIVE after the last octet of a connection that was reset. -/
  | connectionReset
  /-- "connection refused" (§3.10.7.4): the same, where the connection ended
  before this side's SYN was acknowledged. -/
  | connectionRefused
  /-- "error: connection aborted due to user timeout" (§3.10.8): the same,
  where a timeout ended the connection. -/
  | connectionTimedOut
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
  /-- The Diffserv field the segment came with: IP's RECV gives its TOS
  (RFC 1122 §3.4). -/
  diffserv : Nat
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
* `probeExpired t`: the timer of the closed window's probes expired (RFC 9293
  §3.8.6.1): text or the FIN waits for the peer's closed window, and a probe
  is owed.
* `ecnHoldReleased t`: the one-segment ECN pacing hold expired before the
  pending first handoff's retransmission deadline (RFC 3168 §6.1.2).
* `lowerDeferred t seq syn`: TCP handed its first sequence-occupying segment,
  or a probe of the closed window with none unanswered, to the next layer,
  which deferred delivery. `seq` is the first position that waits.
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
  an event TCP responds to (`Entry.input`), and the cause of a path
  reduction right after it (`IcmpPathMtuOk`).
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
  | probeExpired (t : Nat)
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
  | .user t _ | .report t _ | .rtt t _ | .rttCleared t | .timerExpired t | .probeExpired t | .keepAliveExpired t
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
refused, the expiry of the retransmission timer or of the probes' timer, and what IP or the host
hands TCP (an ICMP error, the local address IP selected, the interface
MTUs, path MTU news, a SEND refused as too large, the loss of
sequence-number memory, resource management's request). Every other entry is part of TCP's response: the
segments it sends, its reports, RTT samples, congestion and loss records,
negative advice, and the deletion. -/
def Entry.input : Entry Message → Bool
  | .received .. | .user .. | .refused .. | .timerExpired _ | .keepAliveExpired _ | .icmp .. | .sourceSelected .. => true
  | .interfaceMtus .. | .memoryLost _ | .optionReset .. | .reclaimed _ | .lowerDeferred .. => true
  | .orphanTimerExpired _ | .probeExpired _ | .sizeRefusal .. => true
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

end TcpProtoSpec
