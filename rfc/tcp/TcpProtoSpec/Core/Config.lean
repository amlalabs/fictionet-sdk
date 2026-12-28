import TcpProtoSpec.Core.Log

namespace TcpProtoSpec

/-! ## What the handshake agreed -/

/-- What the handshake fixed: SendMSS, Snd.Wind.Shift, Rcv.Wind.Shift and
Snd.TS.OK. One value per connection, which every prefix of the log must
allow (`AgreedOk`); the rules use it once both sides have sent a SYN.
The local PAWS policy is stored alongside these values, but is not negotiated. -/
structure Agreed where
  sendMss : Nat
  rcvShift : Nat
  sndShift : Nat
  tsOk : Bool
  /-- Local receive policy, not a value negotiated on the wire. RFC 7323
  §5.3 conditions its algorithm on PAWS being used. Timestamp echoing and
  the peer-facing sender clock requirements apply independently. -/
  pawsEnabled : Bool := true
deriving DecidableEq, Repr

/- RFC 7323 §2.2, verbatim:

  This option is an offer, not a promise; both sides MUST send Window
  Scale options in their <SYN> segments to enable window scaling in
  either direction.  If window scaling is enabled, then the TCP that
-/

/- RFC 7323 §2.3, verbatim:

  o  If a TCP receives a <SYN> segment containing a Window Scale
     option, it SHOULD send its own Window Scale option in the
     <SYN,ACK> segment.

  o  The Window Scale option MUST be sent with shift.cnt = R, where R
     is the value that the TCP would like to use for its receive
     window.

  o  Upon receiving a <SYN> segment with a Window Scale option
     containing shift.cnt = S, a TCP MUST set Snd.Wind.Shift to S and
     MUST set Rcv.Wind.Shift to R; otherwise, it MUST set both
     Snd.Wind.Shift and Rcv.Wind.Shift to zero.
-/

/- RFC 7323 §3.2, verbatim:

  A TCP MAY send the TSopt in an initial <SYN> segment (i.e., segment
  containing a SYN bit and no ACK bit), and MAY send a TSopt in
  <SYN,ACK> only if it received a TSopt in the initial <SYN> segment
  for the connection.

  Once TSopt has been successfully negotiated, that is both <SYN> and
  <SYN,ACK> contain TSopt, the TSopt MUST be sent in every non-<RST>
  segment for the duration of the connection, and SHOULD be sent in an
-/

/- RFC 9293 §3.7.1, verbatim:

  3.7.1.  Maximum Segment Size Option

     TCP endpoints MUST implement both sending and receiving the MSS
     Option (MUST-14).

     TCP implementations SHOULD send an MSS Option in every SYN segment
     when its receive MSS differs from the default 536 for IPv4 or 1220
     for IPv6 (SHLD-5), and MAY send it always (MAY-3).

     If an MSS Option is not received at connection setup, TCP
     implementations MUST assume a default send MSS of 536 (576 - 40) for
     IPv4 or 1220 (1280 - 60) for IPv6 (MUST-15).

     The maximum size of a segment that a TCP endpoint really sends, the
     "effective send MSS", MUST be the smaller (MUST-16) of the send MSS
     (that reflects the available reassembly buffer size at the remote
     host, the EMTU_R [19]) and the largest transmission size permitted by
     the IP layer (EMTU_S [19]):

     Eff.snd.MSS = min(SendMSS+20, MMS_S) - TCPhdrsize - IPoptionsize

     where:

     *  SendMSS is the MSS value received from the remote host, or the
        default 536 for IPv4 or 1220 for IPv6, if no MSS Option is
        received.

     *  MMS_S is the maximum size for a transport-layer message that TCP
        may send.

     *  TCPhdrsize is the size of the fixed TCP header and any options.
        This is 20 in the (rare) case that no options are present but may
        be larger if TCP Options are to be sent.  Note that some options
        might not be included on all segments, but that for each segment
        sent, the sender should adjust the data length accordingly, within
        the Eff.snd.MSS.

     *  IPoptionsize is the size of any IPv4 options or IPv6 extension
        headers associated with a TCP connection.  Note that some options
        or extension headers might not be included on all packets, but
        that for each segment sent, the sender should adjust the data
        length accordingly, within the Eff.snd.MSS.

     The MSS value to be sent in an MSS Option should be equal to the
     effective MTU minus the fixed IP and TCP headers.  By ignoring both
     IP and TCP Options when calculating the value for the MSS Option, if
     there are any IP or TCP Options to be sent in a packet, then the
     sender must decrease the size of the TCP data accordingly.  RFC 6691
     [43] discusses this in greater detail.

     The MSS value to be sent in an MSS Option must be less than or equal
     to:

        MMS_R - 20

     where MMS_R is the maximum size for a transport-layer message that
     can be received (and reassembled at the IP layer) (MUST-67).  TCP
     obtains MMS_R and MMS_S from the IP layer; see the generic call
     GET_MAXSIZES in Section 3.4 of RFC 1122.  These are defined in terms
     of their IP MTU equivalents, EMTU_R and EMTU_S [19].

     When TCP is used in a situation where either the IP or TCP headers
     are not fixed, the sender must reduce the amount of TCP data in any
     given packet by the number of octets used by the IP and TCP options.
     This has been a point of confusion historically, as explained in RFC
     6691, Section 3.1.
-/

/-- The values the log allows.

* SendMSS from the peer's SYN segment (MUST-14, MUST-15).
* Window scaling (RFC 7323 §2.2, §2.3): "both sides MUST send Window Scale
  options in their <SYN> segments to enable window scaling"; then
  Snd.Wind.Shift is the peer's S, used as at most 14, and Rcv.Wind.Shift is
  R, the shift.cnt this side sent; "otherwise, it MUST set both
  Snd.Wind.Shift and Rcv.Wind.Shift to zero" (RFC 7323 §2.3).
* Snd.TS.OK (RFC 7323 §3.2): set exactly when TSopt was negotiated, "that is
  both <SYN> and <SYN,ACK> contain TSopt".
  With crossed SYNs, a TSopt only in the peer's <SYN,ACK> (its initial
  <SYN> carried none) allows either outcome: RFC 7323 §3.2 lets a host send
  TSopt later only if it received one in the initial <SYN> or <SYN,ACK>, and
  does not require it to take the crossed <SYN,ACK>'s.
* With crossed SYNs, the peer's initial <SYN> decides Window Scale: a
  Window Scale option only on the peer's crossed <SYN,ACK> (its initial
  <SYN> carried none) leaves both shifts zero (rfc/tcp/DEVIATIONS.md,
  "Window Scale on a crossed SYN,ACK is not taken").

A side may send its SYN more than once, and with crossing SYNs each side sends
two SYN segments, so the SYN "of" a side is not always one segment. Where the
SYN segments of one side disagree about an option, the RFC leaves open which
one the other side acted on, and both outcomes are allowed. Where they agree,
the outcome is fixed. For crossed SYNs, an initially absent option leaves
negotiation pending until the permitted SYNACK exchange or a completing ACK;
only actual bilateral offers enable scaling or timestamps (§2.2, §3.2). -/
def AgreedOk (v : IpVersion) (r : Nat) (tr : List Event) (a : Agreed) : Prop :=
  (∀ ps, peerSyn tr = some ps → SendMss v ps.seg a.sendMss) ∧
  (handshakeSeen tr = true →
    let theirs := peerSyns tr
    let ours := ourSyns tr
    (if crossingSyns tr then
      if windowScaleSeen tr then
        if theirs.any (fun o => o.isInitialSyn && !o.wsValues.isEmpty) then
          a.rcvShift = r ∧ ∃ ps ∈ theirs, ∃ sc ∈ ps.wsValues, a.sndShift = effectiveShift sc
        else a.rcvShift = 0 ∧ a.sndShift = 0
      else if crossingOptionsSettled tr then a.rcvShift = 0 ∧ a.sndShift = 0
      else True
    else
      (((a.rcvShift = 0 ∧ a.sndShift = 0) ∧
          (theirs.any (·.wsValues.isEmpty) = true ∨ ours.any (·.wsValues.isEmpty) = true)) ∨
        (a.rcvShift = r ∧ (∃ ps ∈ theirs, ∃ sc ∈ ps.wsValues, a.sndShift = effectiveShift sc) ∧
          ours.any (fun o => !o.wsValues.isEmpty) = true))) ∧
    (if crossingSyns tr then
      if theirs.any (fun o => !o.tsValues.isEmpty) && ours.any (fun o => !o.tsValues.isEmpty) then
        (theirs.any (fun o => o.isInitialSyn && !o.tsValues.isEmpty) = true → a.tsOk = true)
      else if crossingOptionsSettled tr then a.tsOk = false
      else True
    else
      ((a.tsOk = false ∧
          (theirs.any (·.tsValues.isEmpty) = true ∨ ours.any (·.tsValues.isEmpty) = true)) ∨
        (a.tsOk = true ∧ theirs.any (fun o => !o.tsValues.isEmpty) = true ∧
          ours.any (fun o => !o.tsValues.isEmpty) = true))))

/-- Rcv.Wind.Shift in force after `tr`. -/
def rcvShiftNow (a : Agreed) (tr : List Event) : Nat :=
  if handshakeSeen tr && windowScaleSeen tr then a.rcvShift else 0

/-- Snd.Wind.Shift in force after `tr`. -/
def sndShiftNow (a : Agreed) (tr : List Event) : Nat :=
  if handshakeSeen tr && windowScaleSeen tr then a.sndShift else 0

/-- Snd.TS.OK after actual bilateral timestamp evidence, including crossed
SYNACKs (RFC 7323 §3.2). A final agreement cannot enable TSopt prematurely
while the crossed initial SYNs still leave negotiation pending. -/
def tsOkNow (a : Agreed) (tr : List Event) : Bool :=
  handshakeSeen tr && a.tsOk &&
  (peerSyns tr).any (fun s => !s.tsValues.isEmpty) &&
  (ourSyns tr).any (fun s => !s.tsValues.isEmpty)

/-- SendMSS after `tr`: the agreed one once the peer's SYN segment has
arrived, the default before (MUST-15). -/
def sendMssNow (v : IpVersion) (a : Agreed) (tr : List Event) : Nat :=
  if (peerSyn tr).isSome then a.sendMss else defaultSendMss v

/-! ## What this side fixes -/

/-- What this side fixes for the connection, and the choices the RFC leaves
it. -/
structure LocalConfig where
  /-- MMS_S when the connection opens: the largest transport message the IP
  layer lets it send, excluding the fixed IP header (RFC 9293 §3.7.1,
  RFC 1122 §4.2.2.6 and §3.4 GET_MAXSIZES, RFC 7323 §5.7). An observed environment input; path discovery lowers it
  and confirms larger values up to it (`pathLimit`). -/
  initialPathLimit : Nat := 65515
  /-- IPv6 MMS_S at OPEN when the host supplies separate path limits. -/
  initialIpv6PathLimit : Option Nat := none
  /-- Optional stricter RST acceptance using TSecr (RFC 7323 §5.2). The
  fixed local policy receives previously sent TSvals and the received echo,
  never the RST TSval; its result cannot update timestamp state. -/
  rstEchoCheck : List UInt32 → UInt32 → Bool := fun _ _ => true
  /-- MMS_R: the largest transport message it can receive (§3.7.1). -/
  mmsR : Nat
  /-- RCV.BUFF, the total receive buffer space in octets (RFC 9293
  §3.8.6.2.2: "Suppose the total receive buffer space is RCV.BUFF"), which
  receiver SWS avoidance reads (`ReceiverSwsOk`). -/
  rcvBuff : Nat
  /-- The receive MSS it chose: the value it tells the peer in the MSS option
  (RFC 9293 §3.7.1, "its receive MSS"; MUST-67 bounds what it may send by
  MMS_R - 20). `none` when it chose MMS_R - 20. `MssOfferedOk` (SHLD-5)
  reads it. -/
  rcvMss : Option Nat := none
  /-- R: the shift it would like for its receive window (RFC 7323 §2.3). -/
  rcvShiftWanted : Nat
  /-- Its timestamp clock (RFC 7323 §5.4). -/
  clock : TsClock
  /-- Per-connection timestamp clock offset (RFC 7323 §7.1, RECOMMENDED), a
  function of the connection's addresses and ports `(localPort, remotePort)`.
  Defaults to zero when a single host-wide offset is used. -/
  tsOffset : Network → UInt16 → UInt16 → Nat := fun _ _ _ => 0
  /-- Its ISN clock (MUST-8, `IsnClockOk`): the counter value at time `t`
  (µs), taken modulo 2^32. -/
  isnClock : Nat → Nat
  /-- The ISN offset for a connection, a function of its addresses and ports
  (local port, remote port), the F() of §3.4.1. MUST-9 constrains it
  (`IsnKeyedOk`). -/
  isnOffset : Network → UInt16 → UInt16 → Nat
  /-- It implements the RFC 5961 RST mitigation (§3.10.7.4 second check). -/
  rfc5961Rst : Bool
  /-- Optional bounded out-of-order run table capacity (RFC 2018 §8 bounded
  buffer space exemption in `RetainOutOfOrderOk`); `none` means unbounded. -/
  maxOooRuns : Option Nat := none
  /-- It implements the RFC 5961 SYN mitigation (§3.10.7.4 fourth check). -/
  rfc5961Syn : Bool
  /-- It implements the RFC 5961 ACK check (MAY-12, §3.10.7.4 fifth check). -/
  rfc5961Ack : Bool
  /-- MAX.SND.WND hard-coded "to a maximum permissible window value" in place
  of the largest window received (§3.10.7.4 fifth check). -/
  maxSndWndCap : Option Nat
  /-- Outside SYN-RECEIVED, the RFC 5961 ACK check reaches back at most to
  the first octet after our SYN, also while the SYN is not acknowledged
  (`ackCheckUna`): MAX.SND.WND is capped at the octets acknowledged after it
  (`ackedStreamOffset`), as Linux `tcp_ack`
  (`min(max_window, bytes_acked)`). -/
  boundAckByAcknowledged : Bool := false
  /-- In SYN-SENT, an ACK carrying a nonzero timestamp echo outside the
  timestamps sent since the opening SYN (`synSentUnsentEcho`) is answered with
  a reset (or silently dropped when RST is set), as Linux
  `tcp_rcv_synsent_state_process`. -/
  checkSynSentTsEcho : Bool := false
  /-- It implements the RFC 5961 §7 ACK throttling mechanism (SHOULD), so a
  challenge ACK of the second or fourth check may be withheld
  (`ChallengeOk`). -/
  ackThrottle : Bool := false
  /-- A host-wide ACK throttle of RFC 5961 §7, `(count, interval in ms)`:
  "The system administrator can configure the number of challenge ACKs that
  can be sent out in a given interval." `none` when the host has none; the
  per-connection limit (`ChallengeThrottleOk`) applies either way. -/
  hostChallengeLimit : Option (Nat × Nat) := none
  /-- It implements RFC 6191 TIME-WAIT state reduction with timestamps
  (RFC 9293 §3.6.1 SHLD-4, §3.10.7.4 First Check). -/
  rfc6191 : Bool := false
  /-- A listener silently discards a segment carrying both SYN and FIN that
  reaches the SYN check (after RST and ACK), excluding it from opening and
  from the zero-effective-MSS reset path. -/
  dropListenSynFin : Bool := false
  /-- A nonempty segment overlapping the receive window is acceptable even
  when it begins before RCV.NXT and ends at or past RCV.NXT + RCV.WND, so its
  in-window text can be trimmed and taken (Linux `tcp_sequence`). -/
  acceptWindowOverlap : Bool := false
  /-- A zero-length segment at the right edge RCV.NXT + RCV.WND is acceptable
  even when RCV.WND > 0, so pure ACKs from a peer that filled the window are
  processed (Linux `tcp_sequence`). -/
  acceptRightEdgeEmpty : Bool := false
  /-- A keep-alive timeout after unanswered probes closes with an active `<RST>`
  (`CloseCause.abort`) when no user timeout is in force (`AbortCloseOk`). -/
  keepAliveAbortRst : Bool := false
  /-- Optional per-connection pacing interval (ms) for ACKs owed on
  unacceptable segments occupying no sequence space and on challenge ACKs
  (Linux `tcp_invalid_ratelimit`). `none` keeps canonical unpaced RFC 9293
  §3.10.7.4 and RFC 5961 §7 behavior. -/
  invalidAckPaceMs : Option Nat := none
  /-- It allows RFC 1191 §6.4 path-MTU retransmission of packets that were
  outstanding and oversized at an earlier unconfirmed `.pathMtuReduced` cut,
  across intervening inputs such as partial ACKs, window updates, or ignored
  ICMP notices (`RetransmitTimingOk`). -/
  delayedPathMtuRetry : Bool := false
/-- A fresh connection starts with the default offered Timestamp setting. -/
def LocalConfig.timestampsForNew (_ : LocalConfig) : Bool := false

/- RFC 7323 §7.1, verbatim:

  It is therefore RECOMMENDED to generate a random, per-
  connection offset to be used with the clock source when generating
  the Timestamps option value (see Section 5.4).
-/

/-- The sender's 32-bit TSval at time `t` for connection `(net, lp, rp)`
(RFC 7323 §§4.1, 5.4, 7.1): host clock plus per-connection offset modulo 2^32. -/
def LocalConfig.tsValue (cfg : LocalConfig) (net : Network) (lp rp : UInt16) (t : Nat) : UInt32 :=
  UInt32.ofNat (cfg.clock.offset + cfg.tsOffset net lp rp + cfg.clock.ticks t)

/- RFC 7323 §5.7, verbatim:

  5.7.  IP Fragmentation

     At high data rates, the protection against old segments provided by
     PAWS can be circumvented by errors in IP fragment reassembly (see
     [RFC4963]).  The only way to protect against incorrect IP fragment
     reassembly is to not allow the segments to be fragmented.  This is
     done by setting the Don't Fragment (DF) bit in the IP header.

     Setting the DF bit implies the use of Path MTU Discovery as described
     in [RFC1191], [RFC1981], and [RFC4821]; thus, any TCP implementation
     that implements PAWS MUST also implement Path MTU Discovery.
-/

/- RFC 9293 §3.7.2, verbatim:

  3.7.2.  Path MTU Discovery

     A TCP implementation may be aware of the MTU on directly connected
     links, but will rarely have insight about MTUs across an entire
     network path.  For IPv4, RFC 1122 recommends an IP-layer default
     effective MTU of less than or equal to 576 for destinations not
     directly connected, and for IPv6 this would be 1280.  Using these
     fixed values limits TCP connection performance and efficiency.
     Instead, implementation of Path MTU Discovery (PMTUD) and
     Packetization Layer Path MTU Discovery (PLPMTUD) is strongly
     recommended in order for TCP to improve segmentation decisions.  Both
     PMTUD and PLPMTUD help TCP choose segment sizes that avoid both on-
     path (for IPv4) and source fragmentation (IPv4 and IPv6).

     PMTUD for IPv4 [2] or IPv6 [14] is implemented in conjunction between
     TCP, IP, and ICMP.  It relies both on avoiding source fragmentation
     and setting the IPv4 DF (don't fragment) flag, the latter to inhibit
     on-path fragmentation.  It relies on ICMP errors from routers along
     the path whenever a segment is too large to traverse a link.  Several
     adjustments to a TCP implementation with PMTUD are described in RFC
     2923 in order to deal with problems experienced in practice [27].
     PLPMTUD [31] is a Standards Track improvement to PMTUD that relaxes
     the requirement for ICMP support across a path, and improves
     performance in cases where ICMP is not consistently conveyed, but
     still tries to avoid source fragmentation.  The mechanisms in all
     four of these RFCs are recommended to be included in TCP
     implementations.

     The TCP MSS Option specifies an upper bound for the size of packets
     that can be received (see [43]).  Hence, setting the value in the MSS
     Option too small can impact the ability for PMTUD or PLPMTUD to find
     a larger path MTU.  RFC 1191 discusses this implication of many older
     TCP implementations setting the TCP MSS to 536 (corresponding to the
     IPv4 576 byte default MTU) for non-local destinations, rather than
     deriving it from the MTUs of connected interfaces as recommended.
-/

/-- Read the path limit for the connection's IP version. -/
def LocalConfig.pathVersion (cfg : LocalConfig) (version : IpVersion) : LocalConfig :=
  match version with
  | .v4 => cfg
  | .v6 =>
    match cfg.initialIpv6PathLimit with
    | none => cfg
    | some limit => { cfg with initialPathLimit := limit }

/-- MMS_S at OPEN for IP version `version`: what IP supplies a new
connection on it (RFC 9293 §3.7.1, RFC 1122 §3.3.3). -/
def LocalConfig.mmsSAtOpen (cfg : LocalConfig) (version : IpVersion) : Nat :=
  (cfg.pathVersion version).initialPathLimit

@[simp] theorem LocalConfig.pathVersion_v4 (cfg : LocalConfig) :
    cfg.pathVersion .v4 = cfg := rfl

@[simp] theorem LocalConfig.pathVersion_v6_default (cfg : LocalConfig)
    (h : cfg.initialIpv6PathLimit = none) : cfg.pathVersion .v6 = cfg := by
  simp [LocalConfig.pathVersion, h]

/-- MMS_S now: the largest transport message the IP layer lets the
connection send after `p`, excluding the fixed IP header (RFC 9293 §3.7.1
and RFC 1122 §4.2.2.6). RFC 1122 §3.3.3 requires a means for transport to
learn MMS_S.
It starts at what IP supplied at open (`initialPathLimit`); validated
path-MTU reductions lower it (RFC 1191, RFC 8201, RFC 7323 §5.7), each
recorded no lower than `flooredLimit` takes it (`IcmpError.pathMtuFeedback`,
`IcmpPathMtuOk`); a subsequently confirmed path limit may raise it, but never
above the value at open. -/
def pathLimit (cfg : LocalConfig) (p : List Event) : Nat :=
  p.foldl (fun limit e =>
    match e with
    | .pathMtuReduced _ n => min limit n
    | .pathMtuConfirmed _ n => min cfg.initialPathLimit n
    | _ => limit) cfg.initialPathLimit

/-- The path service requested, as the entry right before this send, a
probe of exactly `limit` octets at this segment's sequence number (RFC 9293
§3.7.2, RFC 4821; `Event.pathProbeRequested`). -/
def probeAuthorized (p : List Event) (x : Tx) (limit : Nat) : Bool :=
  p.getLast?.any fun e => match e with
    | .pathProbeRequested _ seq n => seq == x.seg.header.seq && n == limit
    | _ => false

/-- MMS_S for the segment `x` sent after `p`, read from the IP layer's
inputs in the log (RFC 9293 §3.7.1, MUST-16, and RFC 1122 §4.2.2.6):
the current
`pathLimit`, or, for a discovery probe the path service authorized for this
very segment (`probeAuthorized`), the probe size it authorized. -/
def mmsSFor (cfg : LocalConfig) (p : List Event) (x : Tx) : Nat :=
  match x.pathProbeLimit with
  | some limit => if probeAuthorized p x limit then limit else pathLimit cfg p
  | none => pathLimit cfg p

/- RFC 7323 §5.7, verbatim:

  5.7.  IP Fragmentation

     At high data rates, the protection against old segments provided by
     PAWS can be circumvented by errors in IP fragment reassembly (see
     [RFC4963]).  The only way to protect against incorrect IP fragment
     reassembly is to not allow the segments to be fragmented.  This is
     done by setting the Don't Fragment (DF) bit in the IP header.

     Setting the DF bit implies the use of Path MTU Discovery as described
     in [RFC1191], [RFC1981], and [RFC4821]; thus, any TCP implementation
     that implements PAWS MUST also implement Path MTU Discovery.
-/

/-- RFC 7323 §5.7 requires TCP with PAWS to request nonfragmenting path-MTU
discovery. TCP must obey the current discovery result, and
the packet plus any IP options/extensions must fit it. The IP side of the
contract must validate and report reductions and successful probe results;
this predicate checks TCP use of those inputs, not IP discovery itself. -/
def PathMtuSendOk (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Tx) : Prop :=
  a.pawsEnabled = true → tsOkNow a (p ++ [.sent x]) = true →
    x.dontFragment = true ∧
    match x.pathProbeLimit with
    | none => x.bytes.length + x.loc.ipOptionSize ≤ pathLimit cfg p
    | some limit =>
        probeAuthorized p x limit = true ∧
        limit ≤ cfg.initialPathLimit ∧
        x.bytes.length + x.loc.ipOptionSize ≤ limit

/-- The ISN clock's period: §3.4.1 "M is the 4 microsecond timer". -/
def isnMicrosPerCount : Nat := 4

/- RFC 9293 §3.4.1, verbatim:

  TCP initial sequence numbers are generated from a number sequence
  that monotonically increases until it wraps, known loosely as a
  "clock".  This clock is a 32-bit counter that typically increments at
  least once every roughly 4 microseconds, although it is neither
  assumed to be realtime nor precise, and need not persist across
  reboots.  The clock component is intended to ensure that with a
  Maximum Segment Lifetime (MSL), generated ISNs will be unique since
  it cycles approximately every 4.55 hours, which is much longer than
  the MSL.  Please note that for modern networks that support high data
  rates where the connection might start and quickly advance sequence
  numbers to overlap within the MSL, it is recommended to implement the
  Timestamp Option as mentioned later in Section 3.4.3.

  A TCP implementation MUST use the above type of "clock" for clock-
  driven selection of initial sequence numbers (MUST-8), and SHOULD
-/

/-- MUST-8, "MUST use the above type of 'clock'": "a number sequence that
monotonically increases until it wraps", "a 32-bit counter that typically
increments at least once every roughly 4 microseconds, although it is
neither assumed to be realtime nor precise", and that "cycles approximately
every 4.55 hours, which is much longer than the MSL".

`clk t` is the counter at time `t` (µs) before it is taken modulo 2^32. The
RFC does not quantify "roughly" and "approximately", so the tolerance is the
parameter a statement using this spec must name, below one million parts per
million (as for `TsClockProportional`).

* It never goes back.
* It goes up at least once every 4 microseconds, or `tolPpm` parts per million
  longer.
* Its rate is one count every 4 microseconds: over every interval the time
  its counts stand for differs from the time that passed by at most one count
  plus `tolPpm` parts per million.

A counter that stands still, also one that does so within a millisecond and
then jumps, or one that jumps a whole cycle and so repeats its 32-bit value,
fails. Within the tolerance the counter takes more than an MSL to cycle
(`IsnClockOk.no_cycle_in_msl`), which is what makes ISNs unique within an
MSL. -/
def IsnClockOk (clk : Nat → Nat) (tolPpm : Nat) : Prop :=
  tolPpm < 1000000 ∧
  (∀ t₁ t₂, t₁ ≤ t₂ → clk t₁ ≤ clk t₂) ∧
  (∀ t₁ t₂, t₁ ≤ t₂ → isnMicrosPerCount * (1000000 + tolPpm) ≤ (t₂ - t₁) * 1000000 →
    clk t₁ < clk t₂) ∧
  ∀ t₁ t₂, t₁ ≤ t₂ →
    let counted := isnMicrosPerCount * (clk t₂ - clk t₁)
    let passed := t₂ - t₁
    counted * 1000000 ≤ passed * 1000000 + isnMicrosPerCount * 1000000 + tolPpm * passed ∧
    passed * 1000000 ≤ counted * 1000000 + isnMicrosPerCount * 1000000 + tolPpm * passed

/-- §3.4.1: "it cycles approximately every 4.55 hours, which is much longer
than the MSL": over any interval of at most one MSL the counter advances by
less than 2^32, so two ISN clock values taken within an MSL differ. -/
theorem IsnClockOk.no_cycle_in_msl {clk : Nat → Nat} {tolPpm : Nat}
    (ok : IsnClockOk clk tolPpm) (t₁ t₂ : Nat) (order : t₁ ≤ t₂) (near : t₂ - t₁ ≤ 1000 * mslMs) :
    clk t₂ - clk t₁ < 2 ^ 32 := by
  obtain ⟨tol, -, -, rate⟩ := ok
  have upper := (rate t₁ t₂ order).1
  have scaled := Nat.mul_le_mul_right (t₂ - t₁) (Nat.le_of_lt tol)
  simp only [isnMicrosPerCount, mslMs] at upper near
  omega

/-- The exact 4 microsecond timer, counted from any origin, meets the clock
rule with no tolerance. -/
theorem isnClockOk_exact (origin : Nat) : IsnClockOk (fun t => t / 4 + origin) 0 := by
  simp only [IsnClockOk, isnMicrosPerCount]
  refine ⟨by decide, ?_, ?_, ?_⟩ <;> intros <;> omega

/-- A counter of the right rate that stands still for a millisecond and then
jumps by 250 fails, for every tolerance. -/
theorem isnClockOk_rejects_jumps (tolPpm : Nat) :
    ¬ IsnClockOk (fun t => 250 * (t / 1000)) tolPpm := fun ⟨tol, _, counts, _⟩ =>
  absurd (counts 0 8 (by decide) (by simp only [isnMicrosPerCount]; omega)) (by decide)

/- RFC 6528 §3, verbatim:

  3.  Proposed Initial Sequence Number Generation Algorithm

     TCP SHOULD generate its Initial Sequence Numbers with the expression:

        ISN = M + F(localip, localport, remoteip, remoteport, secretkey)

     where M is the 4 microsecond timer, and F() is a pseudorandom
     function (PRF) of the connection-id.  F() MUST NOT be computable from
     the outside, or an attacker could still guess at sequence numbers
     from the ISN used for some other connection.  The PRF could be
     implemented as a cryptographic hash of the concatenation of the
     connection-id and some secret data; MD5 [RFC1321] would be a good
     choice for the hash function.

     The result of F() is no more secure than the secret key.  If an
     attacker is aware of which cryptographic hash function is being used
     by the victim (which we should expect), and the attacker can obtain
     enough material (i.e., ISNs selected by the victim), the attacker may
     simply search the entire secret-key space to find matches.  To
     protect against this, the secret key should be of a reasonable
     length.  Key lengths of 128 bits should be adequate.  The secret key
     can either be a true random number [RFC4086] or some per-host secret.
     A possible mechanism for protecting the secret key would be to change
     it on occasion.  For example, the secret key could be changed
     whenever one of the following events occur:

     o  The system is being bootstrapped (e.g., the secret key could be a
        combination of some secret and the boot time of the machine).

     o  Some predefined/random time has expired.

     o  The secret key has been used sufficiently often that it should be
        regarded as insecure at that point.

     Note that changing the secret would change the ISN space used for
     reincarnated connections, and thus could cause the 4.4BSD heuristics
     to fail; to maintain safety, either dead connection state could be
     kept or a quiet time observed for two maximum segment lifetimes
     before such a change.

     It should be noted that while there have been concerns about the
     security properties of MD5 [RFC6151], the algorithm specified in this
     document simply aims at reducing the chances of an off-path attacker
     guessing the ISN of a new connection, and thus in our threat model it
     is not worth the effort for an attacker to try to learn the secret
     key.  Since MD5 is faster than other "stronger" alternatives, and is
     used in virtually all existing implementations of this algorithm, we
     consider that use of MD5 in the specified algorithm is acceptable.
     However, implementations should consider the trade-offs involved in
     using functions with stronger security properties, and employ them if
     it is deemed appropriate.
-/

/- RFC 9293 §3.4.1, verbatim:

  ISN = M + F(localip, localport, remoteip, remoteport, secretkey)

  where M is the 4 microsecond timer, and F() is a pseudorandom
  function (PRF) of the connection's identifying parameters ("localip,
  localport, remoteip, remoteport") and a secret key ("secretkey")
  (SHLD-1).  F() MUST NOT be computable from the outside (MUST-9), or
-/

/-- RFC 9293 section 3.4.1 and RFC 6528 section 3: in ISN = M + F(), M is
    the timer and F() takes the secret key. `cfgOf secret` is this side's
    configuration for the secret `secret`. The timer is the same for every
    secret. Otherwise a timer origin that subtracts F() could make the wire
    ISN public while F() has the keyed form. -/
def IsnClockIndependent {Secret : Type} (cfgOf : Secret → LocalConfig) : Prop :=
  ∀ secret₁ secret₂, (cfgOf secret₁).isnClock = (cfgOf secret₂).isnClock

/- RFC 9293 §3.4.1, verbatim:

  ISN = M + F(localip, localport, remoteip, remoteport, secretkey)

  where M is the 4 microsecond timer, and F() is a pseudorandom
  function (PRF) of the connection's identifying parameters ("localip,
  localport, remoteip, remoteport") and a secret key ("secretkey")
  (SHLD-1).  F() MUST NOT be computable from the outside (MUST-9), or
  an attacker could still guess at sequence numbers from the ISN used
  for some other connection.  The PRF could be implemented as a
  cryptographic hash of the concatenation of the TCP connection
  parameters and some secret data.  For discussion of the selection of
  a specific hash algorithm and management of the secret key data,
  please see Section 3 of [42].
-/

/- RFC 6528 §3, verbatim:

  3.  Proposed Initial Sequence Number Generation Algorithm

     TCP SHOULD generate its Initial Sequence Numbers with the expression:

        ISN = M + F(localip, localport, remoteip, remoteport, secretkey)

     where M is the 4 microsecond timer, and F() is a pseudorandom
     function (PRF) of the connection-id.  F() MUST NOT be computable from
     the outside, or an attacker could still guess at sequence numbers
     from the ISN used for some other connection.  The PRF could be
     implemented as a cryptographic hash of the concatenation of the
     connection-id and some secret data; MD5 [RFC1321] would be a good
     choice for the hash function.

     The result of F() is no more secure than the secret key.  If an
     attacker is aware of which cryptographic hash function is being used
     by the victim (which we should expect), and the attacker can obtain
     enough material (i.e., ISNs selected by the victim), the attacker may
     simply search the entire secret-key space to find matches.  To
     protect against this, the secret key should be of a reasonable
     length.  Key lengths of 128 bits should be adequate.  The secret key
     can either be a true random number [RFC4086] or some per-host secret.
     A possible mechanism for protecting the secret key would be to change
     it on occasion.  For example, the secret key could be changed
     whenever one of the following events occur:

     o  The system is being bootstrapped (e.g., the secret key could be a
        combination of some secret and the boot time of the machine).

     o  Some predefined/random time has expired.

     o  The secret key has been used sufficiently often that it should be
        regarded as insecure at that point.

     Note that changing the secret would change the ISN space used for
     reincarnated connections, and thus could cause the 4.4BSD heuristics
     to fail; to maintain safety, either dead connection state could be
     kept or a quiet time observed for two maximum segment lifetimes
     before such a change.

     It should be noted that while there have been concerns about the
     security properties of MD5 [RFC6151], the algorithm specified in this
     document simply aims at reducing the chances of an off-path attacker
     guessing the ISN of a new connection, and thus in our threat model it
     is not worth the effort for an attacker to try to learn the secret
     key.  Since MD5 is faster than other "stronger" alternatives, and is
     used in virtually all existing implementations of this algorithm, we
     consider that use of MD5 in the specified algorithm is acceptable.
     However, implementations should consider the trade-offs involved in
     using functions with stronger security properties, and employ them if
     it is deemed appropriate.
-/

/- RFC 6528 §4, verbatim:

  4.  Security Considerations

     Good sequence numbers are not a replacement for cryptographic
     authentication, such as that provided by IPsec [RFC4301] or the TCP
     Authentication Option (TCP-AO) [RFC5925].  At best, they are a
     palliative measure.

     If random numbers are used as the sole source of the secret, they
     MUST be chosen in accordance with the recommendations given in
     [RFC4086].

     A security consideration that should be made about the algorithm
     proposed in this document is that it might allow an attacker to count
     the number of systems behind a Network Address Translator (NAT)
     [RFC3022].  Depending on the ISN generators implemented by each of
     the systems behind the NAT, an attacker might be able to count the
     number of systems behind a NAT by establishing a number of TCP
     connections (using the public address of the NAT) and identifying the
     number of different sequence number "spaces".  [Gont2009] discusses
     how this and other information leakages at NATs could be mitigated.

     An eavesdropper who can observe the initial messages for a connection
     can determine its sequence number state, and may still be able to
     launch sequence number guessing attacks by impersonating that
     connection.  However, such an eavesdropper can also hijack existing
     connections [Joncheray1995], so the incremental threat is not that
     high.  Still, since the offset between a fake connection and a given
     real connection will be more or less constant for the lifetime of the
     secret, it is important to ensure that attackers can never capture

     such packets.  Typical attacks that could disclose them include both
     eavesdropping and the variety of routing attacks discussed in
     [Bellovin1989].

     Off-path attacks against TCP connections require the attacker to
     guess or know the four-tuple (localip, localport, remoteip,
     remoteport) that identifies the target connection.  TCP port number
     randomization [RFC6056] reduces the chances of an attacker of
     guessing such a four-tuple by obfuscating the selection of TCP
     ephemeral ports, therefore contributing to the mitigation of such
     attacks.  [RFC6056] provides advice on the selection of TCP ephemeral
     ports, such that the overall protection of TCP connections against
     off-path attacks is improved.

     [CPNI-TCP] contains a discussion of all the currently known attacks
     that require an attacker to know or be able to guess the TCP sequence
     numbers in use by the target connection.
-/

/- RFC 6528 §3, verbatim:

   where M is the 4 microsecond timer, and F() is a pseudorandom
   function (PRF) of the connection-id.  F() MUST NOT be computable from
   the outside, or an attacker could still guess at sequence numbers
   from the ISN used for some other connection.
-/

/-- RFC 9293 section 3.4.1 (MUST-9) and RFC 6528 section 3: structural keyed
    ISN rule. `cfgOf secret` is this side's configuration for `secret`, and
    `F()` is its `isnOffset`.
    1. The 4-microsecond timer `M` (`isnClock`) does not depend on `secret`
       (`IsnClockIndependent`), so a timer cannot cancel `F()`.
    2. `F()` genuinely depends on `secret` (not fixed in advance across keys).
    3. `F()` genuinely depends on the connection 4-tuple `(net, lp, rp)` (not
       constant across connections for a given key).
    The cryptographic unpredictability property ("F() MUST NOT be computable
    from the outside") is stated separately as the named assumption structure
    `IsnPrfOk` below (never an axiom). Which PRF and which secret are this
    side's choice (RFC 6528 section 3). -/
def IsnKeyedOk {Secret : Type} (cfgOf : Secret → LocalConfig) : Prop :=
  IsnClockIndependent cfgOf ∧
  (∃ s₁ s₂ net lp rp, (cfgOf s₁).isnOffset net lp rp ≠ (cfgOf s₂).isnOffset net lp rp) ∧
  (∃ (s : Secret) (net₁ net₂ : Network) (lp₁ rp₁ lp₂ rp₂ : UInt16),
    (net₁, lp₁, rp₁) ≠ (net₂, lp₂, rp₂) ∧
    (cfgOf s).isnOffset net₁ lp₁ rp₁ ≠ (cfgOf s).isnOffset net₂ lp₂ rp₂)

/-- Named cryptographic assumption for RFC 9293 section 3.4.1 (MUST-9) and
    RFC 6528 section 3 ("F() MUST NOT be computable from the outside, or an
    attacker could still guess at sequence numbers from the ISN used for some
    other connection"): knowing `F()` on one connection-id `(net₁, lp₁, rp₁)`
    does not determine `F()` on any distinct connection-id `(net₂, lp₂, rp₂)`.
    Stated as an explicit `Prop` structure rather than an axiom so concrete
    cipher instantiations (e.g., 20-round ChaCha20) make the cryptographic PRF
    assumption explicit in theorem hypotheses. -/
structure IsnPrfOk {Secret : Type} (cfgOf : Secret → LocalConfig) : Prop where
  unpredictable :
    ∀ s (net₁ net₂ : Network) (lp₁ rp₁ lp₂ rp₂ : UInt16),
      (net₁, lp₁, rp₁) ≠ (net₂, lp₂, rp₂) →
      ∃ s', (cfgOf s').isnOffset net₁ lp₁ rp₁ = (cfgOf s).isnOffset net₁ lp₁ rp₁ ∧
            (cfgOf s').isnOffset net₂ lp₂ rp₂ ≠ (cfgOf s).isnOffset net₂ lp₂ rp₂


end TcpProtoSpec
