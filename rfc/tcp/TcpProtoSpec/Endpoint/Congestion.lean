import TcpProtoSpec.Endpoint.LossDetection

namespace TcpProtoSpec

variable {Message : Type}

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

/- RFC 6675 §5, verbatim:

   (3) The TCP MAY transmit previously unsent data segments as per
       Limited Transmit [RFC5681], except that the number of octets
       which may be sent is governed by pipe and cwnd as follows:

       (3.1) Set HighRxt to HighACK.

       (3.2) Run SetPipe ().

       (3.3) If (cwnd - pipe) >= 1 SMSS, there exists previously unsent
             data, and the receiver's advertised window allows, transmit
             up to 1 SMSS of data starting with the octet HighData+1 and
             update HighData to reflect this transmission, then return
             to (3.2).
-/

/-- RFC 6675 §4 `SetPipe` with HighRxt at HighACK (§5 step 3.1): the
outstanding octets neither SACKed nor lost. None is at or below HighRxt, so
none counts a second time. -/
def limitedTransmitPipe (a : Agreed) (tr : List (Entry Message)) : Nat :=
  let st := sndState a (proj tr)
  ((List.range (st.nxt - st.una).toNat).filter fun i =>
    let y := st.una + UInt32.ofNat i
    !(sackedBlocksSinceRto a tr).any (·.holds y) && !sackIsLost a tr y).length

/-- On a connection using SACK a Limited Transmit send needs "(cwnd - pipe)
>= 1 SMSS" (RFC 6675 §5 step 3.3). Without SACK only RFC 3042 §2 bounds it. -/
def limitedTransmitRoom (a : Agreed) (tr : List (Entry Message)) : Bool :=
  !sackAgreed (proj tr) ||
    (congestionNow tr).any fun c => decide (c.smss ≤ c.cwnd - limitedTransmitPipe a tr)

/- RFC 3042 §2, verbatim:

   When a TCP sender has previously unsent data queued for transmission
   it SHOULD use the Limited Transmit algorithm, which calls for a TCP
   sender to transmit new data upon the arrival of the first two
   consecutive duplicate ACKs when the following conditions are
   satisfied:

     * The receiver's advertised window allows the transmission of the
       segment.

     * The amount of outstanding data would remain less than or equal
       to the congestion window plus 2 segments.  In other words, the
       sender can only send two segments beyond the congestion window
       (cwnd).
-/

/-- A Limited Transmit send (RFC 3042 §2): new data at SND.NXT while the
duplicate ACKs allow it, within the receiver's advertised window
(`effectiveWindow`, from SND.UNA), with the outstanding data, this segment
included, at most cwnd plus 2*SMSS, and with SACK a segment's room in the
pipe (`limitedTransmitRoom`). -/
def limitedTransmitSend (a : Agreed) (tr : List (Entry Message)) (s : Segment) : Bool :=
  let p := proj tr
  let outstanding := flightSize a p + s.data.length
  limitedTransmitAllowed a tr && limitedTransmitRoom a tr &&
    decide (outstanding ≤ ((effectiveWindow a p).map (·.2)).getD 0) &&
    (congestionNow tr).any (fun c => decide (outstanding ≤ c.cwnd + 2 * c.smss)) &&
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

end TcpProtoSpec
