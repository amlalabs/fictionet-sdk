import TcpProtoSpec.Core.RecvState

namespace TcpProtoSpec

/-! ### The timestamp state over the log -/

/- RFC 7323 §5.2, verbatim:

  TSval timestamps sent on <SYN> and <SYN,ACK> segments are used to
  initialize PAWS.  PAWS protects against old duplicate non-<SYN>
  segments and duplicate <SYN> segments received while there is a
  synchronized connection.  Duplicate <SYN> and <SYN,ACK> segments
  received when there is no connection will be discarded by the normal
  3-way handshake and sequence number checks of TCP.
-/

/-- TS.Recent at the end of the handshake (RFC 7323 §5.2: "TSval timestamps
sent on <SYN> and <SYN,ACK> segments are used to initialize PAWS"; RFC 7323
section D: on the peer's <SYN> or <SYN,ACK> save SEG.TSval in "the variable
TS.Recent" (RFC 7323 section D), and "Last.ACK.sent is set to RCV.NXT"
(RFC 7323 section D), which is SEG.SEQ+1). -/
def tsInitFrom (x : Rx) : Option TsConn :=
  x.d.tsVal.map fun v =>
    { st := { tsRecent := v, tsRecentValid := true, lastAckSent := x.seg.header.seq + 1 },
      lastSegmentMs := x.t, lastRecordMs := x.t }

/- RFC 7323 §5.3, verbatim:

  5.3.  Basic PAWS Algorithm

     If the PAWS algorithm is used, the following processing MUST be
     performed on all incoming segments for a synchronized connection.
     Also, PAWS processing MUST take precedence over the regular TCP
     acceptability check (Section 3.3 in [RFC0793]), which is performed
     after verification of the received Timestamps option:

     R1)  If there is a Timestamps option in the arriving segment,
          SEG.TSval < TS.Recent, TS.Recent is valid (see later
          discussion), and if the RST bit is not set, then treat the
          arriving segment as not acceptable:

             Send an acknowledgment in reply as specified in Section 3.9
             of [RFC0793], page 69, and drop the segment.

             Note: it is necessary to send an <ACK> segment in order to
             retain TCP's mechanisms for detecting and recovering from
             half-open connections.  For an example, see Figure 10 of
             [RFC0793].

     R2)  If the segment is outside the window, reject it (normal TCP
          processing).

     R3)  If an arriving segment satisfies SEG.TSval >= TS.Recent and
          SEG.SEQ <= Last.ACK.sent (see Section 4.3), then record its
          timestamp in TS.Recent.

     R4)  If an arriving segment is in sequence (i.e., at the left window
          edge), then accept it normally.

     R5)  Otherwise, treat the segment as a normal in-window,
          out-of-sequence TCP segment (e.g., queue it for later delivery
          to the user).

     Steps R2, R4, and R5 are the normal TCP processing steps specified by
     [RFC0793].

     It is important to note that the timestamp MUST be checked only when
     a segment first arrives at the receiver, regardless of whether it is
     in sequence or it must be queued for later delivery.

     Consider the following example.

        Suppose the segment sequence: A.1, B.1, C.1, ..., Z.1 has been
        sent, where the letter indicates the sequence number and the digit
        represents the timestamp.  Suppose also that segment B.1 has been
        lost.  The timestamp in TS.Recent is 1 (from A.1), so C.1, ...,
        Z.1 are considered acceptable and are queued.  When B is
        retransmitted as segment B.2 (using the latest timestamp), it
        fills the hole and causes all the segments through Z to be
        acknowledged and passed to the user.  The timestamps of the queued
        segments are *not* inspected again at this time, since they have
        already been accepted.  When B.2 is accepted, TS.Recent is set to
        2.

     This rule allows reasonable performance under loss.  A full window of
     data is in transit at all times, and after a loss a full window less
     one segment will show up out of sequence to be queued at the receiver
     (e.g., up to ~2^30 bytes of data); the Timestamps option must not
     result in discarding this data.

     In certain unlikely circumstances, the algorithm of rules R1-R5 could
     lead to discarding some segments unnecessarily, as shown in the
     following example:

        Suppose again that segments: A.1, B.1, C.1, ..., Z.1 have been
        sent in sequence and that segment B.1 has been lost.  Furthermore,
        suppose delivery of some of C.1, ... Z.1 is delayed until *after*
        the retransmission B.2 arrives at the receiver.  These delayed
        segments will be discarded unnecessarily when they do arrive,
        since their timestamps are now out of date.

     This case is very unlikely to occur.  If the retransmission was
     triggered by a timeout, some of the segments C.1, ... Z.1 must have
     been delayed longer than the RTO time.  This is presumably an
     unlikely event, or there would be many spurious timeouts and
     retransmissions.  If B's retransmission was triggered by the "Fast
     Retransmit" algorithm, i.e., by duplicate <ACK>s, then the queued
     segments that caused these <ACK>s must have been received already.

     Even if a segment were delayed past the RTO, the Fast Retransmit
     mechanism [Jacobson90c] will cause the delayed segments to be
     retransmitted at the same time as B.2, avoiding an extra RTT and,
     therefore, causing a very small performance penalty.

     We know of no case with a significant probability of occurrence in
     which timestamps will cause performance degradation by unnecessarily
     discarding segments.
-/

/- RFC 5961 §4.2, verbatim:

  After sending the acknowledgment, TCP MUST drop the unacceptable
  segment and stop processing further.
-/

/- RFC 5961 §5.2, verbatim:

  All incoming segments whose ACK value doesn't satisfy the
  above condition MUST be discarded and an ACK sent back.
-/

/-- What an arriving segment does to the timestamp state `c` after the log
`p`, and the verdict.

* Before the peer's SYN segment: that SYN segment, when processed,
  initializes TS.Recent and is accepted; anything else is not in window (the
  rules of RFC 9293 §3.10.7.2 and §3.10.7.3, `ActionOk`, handle it).
* On a connection that negotiated TSopt: invalidation if PAWS is used
  (§5.5), then PAWS (§5.3, rules R1-R3). If local PAWS is disabled, the
  regular window verdict is used without rejecting an older timestamp;
  the §4.3 echo update still requires an eligible, nondecreasing TSval.
  Per RFC 5961 §§4.2, 5.2 and RFC 9293 §3.10.7.4 fifth check, segments that
  are dropped or challenged before processing (`x.d.action != .process`
  or missing ACK) do not update `TS.Recent` or `lastRecordMs`. A processed
  segment whose old SYN was trimmed off (§3.10.7.4) does, like any other:
  §4.3 (2) asks only for its TSval and SEG.SEQ.
  The time of the last recording is retained for the 24-day rule.
* Otherwise (TSopt not negotiated, so TSopts are ignored, §3.2): the
  acceptability verdict; a handshake SYN may still initialize TS.Recent. -/
def rxEffect (a : Agreed) (c : Option TsConn) (p : List Event) (x : Rx) :
    PawsVerdict × Option TsConn :=
  let tick (c : TsConn) : TsConn := { c with lastSegmentMs := x.t }
  let byWindow : PawsVerdict := if x.d.inWindow then .accept else .outsideWindow
  if (peerSyn p).isNone then
    if x.seg.isSyn && x.d.action == .process then (.accept, tsInitFrom x)
    else (.outsideWindow, c.map tick)
  else
    match c with
    | none =>
      (byWindow, if tsOkNow a (p ++ [.received x]) && isHandshakeSyn p x &&
        (x.d.action == .process || crossingSynAck p x) && !x.seg.header.flags.rst
        then tsInitFrom x else none)
    | some c =>
      if tsOkNow a p then
        let st1 := if x.d.invalidate then { c.st with tsRecentValid := false } else c.st
        let pr := paws st1 x.seg x.d.tsVal x.d.inWindow
        let record :=
          x.d.action == .process && x.seg.header.flags.ack &&
          pawsRecords st1 x.seg x.d.tsVal x.d.inWindow
        ((if a.pawsEnabled then pr.1 else byWindow),
         some { st := if record then pr.2 else st1,
                lastSegmentMs := x.t,
                lastRecordMs := if record then x.t else c.lastRecordMs })
      else (byWindow, some (tick c))

/-- A sent segment records its time. An ACK of the connection's receive
sequence advances Last.ACK.sent (RFC 7323 §4.3). -/
def tsAfterSend (c : TsConn) (x : Tx) : TsConn :=
  { c with
    st := if x.seg.header.flags.ack && !x.seg.header.flags.rst then
      { c.st with lastAckSent := x.seg.header.ack }
    else c.st
    lastSegmentMs := x.t }

theorem tsAfterSend_rst (c : TsConn) (x : Tx) (reset : x.seg.header.flags.rst = true) :
    tsAfterSend c x = { c with lastSegmentMs := x.t } := by
  simp [tsAfterSend, reset]

def tsStep (a : Agreed) (c : Option TsConn) (pe : List Event × Event) : Option TsConn :=
  match pe.2 with
  | .sent x => c.map fun c => tsAfterSend c x
  | .received x => (rxEffect a c pe.1 x).2
  | _ => c

/-- The timestamp state after the log: TS.Recent is set only from TSvals of
segments that actually arrived, by the handshake and by R3. -/
def tsState (a : Agreed) (tr : List Event) : Option TsConn :=
  (withPrefix tr).foldl (tsStep a) none

/- RFC 7323 §5.5, verbatim:

  5.5.  Outdated Timestamps

     If a connection remains idle long enough for the timestamp clock of
     the other TCP to wrap its sign bit, then the value saved in TS.Recent
     will become too old; as a result, the PAWS mechanism will cause all
     subsequent segments to be rejected, freezing the connection (until
     the timestamp clock wraps its sign bit again).

     With the chosen range of timestamp clock frequencies (1 sec to 1 ms),
     the time to wrap the sign bit will be between 24.8 days and 24800
     days.  A TCP connection that is idle for more than 24 days and then
     comes to life is exceedingly unusual.  However, it is undesirable in
     principle to place any limitation on TCP connection lifetimes.

     We therefore require that an implementation of PAWS include a
     mechanism to "invalidate" the TS.Recent value when a connection is
     idle for more than 24 days.  (An alternative solution to the problem
     of outdated timestamps would be to send keep-alive segments at a very
     low rate, but still more often than the wrap-around time for
     timestamps, e.g., once a day.  This would impose negligible overhead.
     However, the TCP specification has never included keep-alives, so the
     solution based upon invalidation was chosen.)

     Note that a TCP does not know the frequency, and therefore the wrap-
     around time, of the other TCP, so it must assume the worst.  The
     validity of TS.Recent needs to be checked only if the basic PAWS
     timestamp check fails, i.e., only if SEG.TSval < TS.Recent.  If
     TS.Recent is found to be invalid, then the segment is accepted,
     regardless of the failure of the timestamp check, and rule R3 updates
     TS.Recent with the TSval from the new segment.

     To detect how long the connection has been idle, the TCP MAY update a
     clock or timestamp value associated with the connection whenever
     TS.Recent is updated, for example.  The details will be
     implementation dependent.
-/

/-- The invalidation choice (RFC 7323 §5.5), bounded on both sides:

* when the timestamp check fails, it MUST happen if the connection has
  been idle (no segment sent or received) for more than 24 days ("require that an implementation of PAWS
  include a mechanism to 'invalidate' the TS.Recent value when a connection
  is idle for more than 24 days");
* it may happen only when TS.Recent has not been recorded for more than 24
  days (§5.5 leaves the idle clock to the implementation, with "update a
  clock ... whenever TS.Recent is updated" as its example; invalidation is
  sanctioned only for an outdated TS.Recent).

Section 5.5 permits checking validity only when the timestamp test fails,
so a fresh timestamp need not trigger invalidation. RST segments do not
undergo PAWS (§5.2). Without PAWS running there is nothing to invalidate. -/
def InvalidateOk (a : Agreed) (p : List Event) (x : Rx) : Prop :=
  match tsState a p with
  | some c =>
    if a.pawsEnabled && tsOkNow a p && !x.seg.header.flags.rst then
      ((tsIdleLimitMs < x.t - c.lastSegmentMs ∧
        ∃ v, x.d.tsVal = some v ∧ lt32 v c.st.tsRecent = true) → x.d.invalidate = true) ∧
      (x.d.invalidate = true → tsIdleLimitMs < x.t - c.lastRecordMs)
    else x.d.invalidate = false
  | none => x.d.invalidate = false

/- RFC 7323 §3.2, verbatim:

  Once TSopt has been successfully negotiated, that is both <SYN> and
  <SYN,ACK> contain TSopt, the TSopt MUST be sent in every non-<RST>
  segment for the duration of the connection, and SHOULD be sent in an
  <RST> segment (see Section 5.2 for details).  The TCP SHOULD remember
  this state by setting a flag, referred to as Snd.TS.OK, to one.  If a

  non-<RST> segment is received without a TSopt, a TCP SHOULD silently
  drop the segment.  A TCP MUST NOT abort a TCP connection because any
  segment lacks an expected TSopt.
-/

/-- A non-<RST> segment without a Timestamps option on a synchronized
connection with Snd.TS.OK: RFC 7323 §3.2 "If a non-<RST> segment is received
without a TSopt, a TCP SHOULD silently drop the segment". -/
def missingTs (a : Agreed) (p : List Event) (x : Rx) : Bool :=
  synced a p && tsOkNow a p && !x.seg.header.flags.rst && x.seg.tsValues.isEmpty

/-! ### The ECN state over the log -/

/- RFC 3168 §6.1.3, verbatim:

  6.1.3.  The TCP Receiver

     When TCP receives a CE data packet at the destination end-system, the
     TCP data receiver sets the ECN-Echo flag in the TCP header of the
     subsequent ACK packet.  If there is any ACK withholding implemented,
     as in current "delayed-ACK" TCP implementations where the TCP
     receiver can send an ACK for two arriving data packets, then the
     ECN-Echo flag in the ACK packet will be set to '1' if the CE
     codepoint is set in any of the data packets being acknowledged.  That
     is, if any of the received data packets are CE packets, then the
     returning ACK has the ECN-Echo flag set.

     To provide robustness against the possibility of a dropped ACK packet
     carrying an ECN-Echo flag, the TCP receiver sets the ECN-Echo flag in
     a series of ACK packets sent subsequently.  The TCP receiver uses the
     CWR flag received from the TCP sender to determine when to stop
     setting the ECN-Echo flag.

     After a TCP receiver sends an ACK packet with the ECN-Echo bit set,
     that TCP receiver continues to set the ECN-Echo flag in all the ACK
     packets it sends (whether they acknowledge CE data packets or non-CE

     data packets) until it receives a CWR packet (a packet with the CWR
     flag set).  After the receipt of the CWR packet, acknowledgments for
     subsequent non-CE data packets do not have the ECN-Echo flag set. If
     another CE packet is received by the data receiver, the receiver
     would once again send ACK packets with the ECN-Echo flag set.  While
     the receipt of a CWR packet does not guarantee that the data sender
     received the ECN-Echo message, this does suggest that the data sender
     reduced its congestion window at some point *after* it sent the data
     packet for which the CE codepoint was set.

     We have already specified that a TCP sender is not required to reduce
     its congestion window more than once per window of data.  Some care
     is required if the TCP sender is to avoid unnecessary reductions of
     the congestion window when a window of data includes both dropped
     packets and (marked) CE packets.  This is illustrated in [Floyd98].
-/

/-- ECN-Echo is on (RFC 3168 §6.1.3): a CE mark taken as congestion turns it
on, and "continues to set the ECN-Echo flag in all the ACK packets it sends
... until it receives a CWR packet"; a CE mark on the CWR packet itself keeps
it on ("acknowledgments for subsequent non-CE data packets do not have the
ECN-Echo flag set"). -/
def eceOn (tr : List Event) : Bool :=
  (rxs tr).foldl (fun on r =>
    if r.d.ceHonored then true
    else if r.seg.header.flags.cwr && r.d.action == .process then false
    else on) false

/-- `x`, received after `p`, is the peer's opening SYN again at a passive open
in SYN-RECEIVED: it stands at IRS and passed PAWS, before our SYN was
acknowledged and before CLOSE. The rules on the reply name the same segments
(`passiveSynRetry_eq`). -/
def repeatsOpeningSyn (p : List Event) (x : Rx) : Bool :=
  let f := x.seg.header.flags
  !ourSynAcked p && (ourFinSeq p).isNone && passiveOpen p && !closeRequestedIn p && !reopenedLog p &&
    (x.d.verdict == .outsideWindow || x.d.verdict == .accept) && f.syn && !f.ack && !f.rst &&
    (peerSyn p).any (fun syn => syn.seg.header.seq == x.seg.header.seq)

/- RFC 3168 §6.1.1.1, verbatim:

  (1) Host A: Sends an ECN-setup SYN.
  (2) Host B: Sends an ECN-setup SYN/ACK, packet is dropped or delayed.
  (3) Host A: Sends a non-ECN-setup SYN.
  (4) Host B: Sends a non-ECN-setup SYN/ACK.

  We note that in this case, following the procedures above, neither
  Host A nor Host B may set the ECT bit on data packets.
-/

/-- The peer sent a non-ECN-setup SYN or SYN,ACK in the handshake: one of
`peerSyns`, or its opening SYN again without ECN (§6.1.1.1), whether that SYN
was answered or not. -/
def ecnRefused (tr : List Event) : Bool :=
  (peerSyns tr).any (·.isNonEcnSetup) ||
    (withPrefix tr).any fun pe => match pe.2 with
      | .received x => x.seg.isNonEcnSetup && repeatsOpeningSyn pe.1 x
      | _ => false

/- RFC 3168 §6.1.1, verbatim:

  * If a host has sent at least one ECN-setup SYN or ECN-setup SYN-
    ACK packet, and has received no non-ECN-setup SYN or non-ECN-
    setup SYN-ACK packet, then if that host receives TCP data
    packets with ECT and CE codepoints set in the IP header, then
    that host MUST process these packets as specified for an ECN-
    capable connection.
-/

/-- RFC 3168 §6.1.1: "If a host has sent at least one ECN-setup SYN or
ECN-setup SYN-ACK packet, and has received no non-ECN-setup SYN or
non-ECN-setup SYN-ACK packet, then if that host receives TCP data packets
with ECT and CE codepoints set in the IP header, then that host MUST process
these packets as specified for an ECN-capable connection." Only SYNs of
the handshake (`ecnRefused`) determine negotiation, not rejected/spoofed SYNs. -/
def ecnRequired (tr : List Event) : Bool :=
  (txs tr).any (·.seg.isEcnSetup) && !ecnRefused tr

/- RFC 3168 §6.1.1, verbatim:

  * A host MUST NOT set ECT on data packets unless it has sent at
    least one ECN-setup SYN or ECN-setup SYN-ACK packet, and has
    received at least one ECN-setup SYN or ECN-setup SYN-ACK packet,
    and has sent no non-ECN-setup SYN or non-ECN-setup SYN-ACK
    packet.  If a host has received at least one non-ECN-setup SYN
    or non-ECN-setup SYN-ACK packet, then it SHOULD NOT set ECT on
    data packets.

  * If a host ever sets the ECT codepoint on a data packet, then
    that host MUST correctly set/clear the CWR TCP bit on all
    subsequent packets in the connection.

  * If a host has sent at least one ECN-setup SYN or ECN-setup SYN-
    ACK packet, and has received no non-ECN-setup SYN or non-ECN-
    setup SYN-ACK packet, then if that host receives TCP data
    packets with ECT and CE codepoints set in the IP header, then
    that host MUST process these packets as specified for an ECN-
    capable connection.

  * A host that is not willing to use ECN on a TCP connection SHOULD
    clear both the ECE and CWR flags in all non-ECN-setup SYN and/or
    SYN-ACK packets that it sends to indicate this unwillingness.
    Receivers MUST correctly handle all forms of the non-ECN-setup
    SYN and SYN-ACK packets.
-/

/-- RFC 3168 §6.1.1: "A host MUST NOT set ECT on data packets unless it has
sent at least one ECN-setup SYN or ECN-setup SYN-ACK packet, and has received
at least one ECN-setup SYN or ECN-setup SYN-ACK packet, and has sent no
non-ECN-setup SYN or non-ECN-setup SYN-ACK packet." Only SYNs of the
handshake (`peerSyns`, `ecnRefused`) count toward negotiation. The same
section goes on: "If a host has received at least one non-ECN-setup SYN or
non-ECN-setup SYN-ACK packet, then it SHOULD NOT set ECT on data packets"; a
received non-ECN-setup handshake SYN or SYN,ACK also rules marking out. In a simultaneous open where
our ECN-setup SYN crosses the peer's non-ECN-setup SYN and the peer's
ECN-setup SYN,ACK follows, no data is marked. -/
def ecnMayMark (tr : List Event) : Bool :=
  (txs tr).any (·.seg.isEcnSetup) && (peerSyns tr).any (·.isEcnSetup) &&
  !(txs tr).any (·.seg.isNonEcnSetup) && !ecnRefused tr

/-- ECT was set on an earlier sent segment. -/
def ectEver (tr : List Event) : Bool := (txs tr).any (·.ect)

/- RFC 3168 §6.1.2, verbatim:

  When an ECN-Capable TCP sender reduces its congestion window for any
  reason (because of a retransmit timeout, a Fast Retransmit, or in
  response to an ECN Notification), the TCP sender sets the CWR flag in
  the TCP header of the first new data packet sent after the window
  reduction.  If that data packet is dropped in the network, then the

  sending TCP will have to reduce the congestion window again and
  retransmit the dropped packet.

  We ensure that the "Congestion Window Reduced" information is
  reliably delivered to the TCP receiver.  This comes about from the
  fact that if the new data packet carrying the CWR flag is dropped,
  then the TCP sender will have to again reduce its congestion window,
  and send another new data packet with the CWR flag set.  Thus, the
  CWR bit in the TCP header SHOULD NOT be set on retransmitted packets.

  When the TCP data sender is ready to set the CWR bit after reducing
  the congestion window, it SHOULD set the CWR bit only on the first
  new data packet that it transmits.
-/

/-- A congestion window reduction has not yet been followed by a new data
segment (not a window probe), so the next one must carry CWR (RFC 3168
§6.1.2: "the TCP sender sets the CWR flag in the TCP header of the first new
data packet sent after the window reduction"). -/
def cwrPending (a : Agreed) (tr : List Event) : Bool :=
  (withPrefix tr).foldl (fun pend pe =>
    match pe.2 with
    | .cwndReduced _ => true
    | .sent t =>
      if !t.seg.header.flags.syn && newData a pe.1 t.seg && !isProbe a pe.1 t.seg then false else pend
    | _ => pend) false


end TcpProtoSpec
