import TcpProtoSpec.Endpoint.IpInterface
import TcpProtoSpec.Endpoint.RetransmitTiming
import TcpProtoSpec.Endpoint.RetryThresholds

namespace TcpProtoSpec

variable {Message : Type}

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
  (∀ i t, tr[i]? = some (.wire (.closed t .timeout)) →
    ∀ j te, inResponse tr j i = true → tr[j]? = some (.timerExpired te) →
    let q := tr.take (j + 1)
    ∀ y, earliestRtoPosition a q = some y →
    ∀ r2, (thresholds cfg a q y).2 = some r2 →
    reached a q y te r2 = true →
    reportsOn cfg (tr.take i) = true →
    ∃ k t', k < i ∧ tr[k]? = some (.report t' .excessiveRetransmission)) ∧
  (∀ i t, tr[i]? = some (.wire (.closed t .timeout)) →
    ∀ j te, inResponse tr j i = true → tr[j]? = some (.probeExpired te) →
    let q := tr.take (j + 1)
    ∀ r2, (windowThresholds cfg q).2 = some r2 →
    windowProbesReached a q te r2 = true →
    reportsOn cfg (tr.take i) = true →
    ∃ k t', k < i ∧ tr[k]? = some (.report t' .excessiveRetransmission))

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

end TcpProtoSpec
