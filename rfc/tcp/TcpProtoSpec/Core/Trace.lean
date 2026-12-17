import TcpProtoSpec.Core.SendRules

namespace TcpProtoSpec

/- RFC 9293 §3.10.5, verbatim:

  3.10.5.  ABORT Call

     CLOSED STATE (i.e., TCB does not exist)

     *  If the user should not have access to such a connection, return
        "error: connection illegal for this process".

     *  Otherwise, return "error: connection does not exist".

     LISTEN STATE

     *  Any outstanding RECEIVEs should be returned with "error:
        connection reset" responses.  Delete TCB, enter CLOSED state, and
        return.

     SYN-SENT STATE

     *  All queued SENDs and RECEIVEs should be given "connection reset"
        notification.  Delete the TCB, enter CLOSED state, and return.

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

/- RFC 9293 §3.10.8, verbatim:

  3.10.8.  Timeouts

     USER TIMEOUT

     *  For any state if the user timeout expires, flush all queues,
        signal the user "error: connection aborted due to user timeout" in
        general and for any outstanding calls, delete the TCB, enter the
        CLOSED state, and return.

     RETRANSMISSION TIMEOUT

     *  For any state if the retransmission timeout expires on a segment
        in the retransmission queue, send the segment at the front of the
        retransmission queue again, reinitialize the retransmission timer,
        and return.

     TIME-WAIT TIMEOUT

     *  If the time-wait timeout expires on a connection, delete the TCB,
        enter the CLOSED state, and return.
-/

/- RFC 9293 §3.6.1, verbatim:

  When a connection is closed actively, it MUST linger in the TIME-WAIT
  state for a time 2xMSL (Maximum Segment Lifetime) (MUST-13).
-/

/-- Deleting the connection is allowed (§3.10.5, §3.10.7.4, §3.10.8).

* ABORT: where it sends `<SEQ=SND.NXT><CTL=RST>`, that reset was the entry
  just before.
* Timeout: not in TIME-WAIT, where nothing is outstanding and only the
  time-wait timer runs.
* LAST-ACK: once this side's FIN is acknowledged.
* Orphan FIN-WAIT-2: the active close was acknowledged, and the peer's FIN
  is still outstanding. The endpoint log ties deletion to the release and
  timer expiry.
* TIME-WAIT: "When a connection is closed actively, it MUST linger in the
  TIME-WAIT state for a time 2xMSL" (MUST-13), from the last start of the
  timer.
* The user's CLOSE: in LISTEN or SYN-SENT (§3.10.4), the phases before
  this side processed any segment (`phase` `.start` or `.synSent`); the
  endpoint log ties it to the CLOSE call (`CloseCallOk`).
* The hand-off: in TIME-WAIT, before the 2 MSL of MUST-13 run out, to hand
  a <SYN> that may reopen the connection to a record in LISTEN (RFC 9293
  §3.6.1 MAY-2, RFC 6191 §2, RFC 1122 §4.2.2.13). Of MAY-2's two
  conditions, (1), the larger ISS, holds of the listener's new connection;
  (2), returning to TIME-WAIT if the SYN turns out to be an old duplicate,
  is given up: the TIME-WAIT record has ended, and the new connection
  returns to LISTEN (§3.10.7.4), as Linux does (`tcp_timewait_state_process`,
  `TCP_TW_SYN`). The host rule `HostForm.HandOffsOk` ties the deletion to
  that SYN, the listener and the ISS. -/
def CloseOk (a : Agreed) (p : List Event) (t : Nat) : CloseCause → Prop
  | .abort => abortMayRst a p = true → pendingAbort a p = true
  | .timeout => timeWait a p = false
  | .orphanExpired => finWait2 a p = true
  | .finished => lastAck a p = true ∧ ourFinAcked a p = true
  | .timeWaitDone => timeWait a p = true ∧ twAnchor a p + 2 * mslMs ≤ t
  | .userClose => phase a p = .start ∨ phase a p = .synSent
  | .toListenTimeout => relistens a p = true
  | .hardIcmp _ => phase a p = .synSent ∨ phase a p = .synReceived
  | .handOff => timeWait a p = true

/- RFC 9293 §3.10.7.4, verbatim:

         o  LAST-ACK STATE

            +  The only thing that can arrive in this state is an
               acknowledgment of our FIN.  If our FIN is now
               acknowledged, delete the TCB, enter the CLOSED state, and
               return.
-/

/- RFC 9293 §3.10.8, verbatim:

   TIME-WAIT TIMEOUT

   *  If the time-wait timeout expires on a connection, delete the TCB,
      enter the CLOSED state, and return.
-/

/-- One log entry is correct after the entries before it, and the agreed
values are allowed by the log up to it. Nothing follows the end of the
connection; the reset that `rstClose` owes comes right after it; this side's
own reset is followed by deleting the connection.

Two deletions are not choices but steps of the RFC's processing, so the
entry after them is the deletion:

* LAST-ACK: once this side's FIN is acknowledged, "delete the TCB, enter
  the CLOSED state, and return" (§3.10.7.4); the next entry deletes the
  connection (`CloseCause.finished`).
* TIME-WAIT: "If the time-wait timeout expires on a connection, delete the
  TCB" (§3.10.8). The timer runs 2 MSL from its last start (`twAnchor`,
  MUST-13), so an entry at or after that time is the deletion
  (`CloseCause.timeWaitDone`). -/
def EventOk (net : Network) (cfg : LocalConfig) (a : Agreed) (pe : List Event × Event) : Prop :=
  AgreedOk net.version cfg.rcvShiftWanted (pe.1 ++ [pe.2]) a ∧
  ended pe.1 = false ∧
  (awaitingRstClose pe.1 = true → ∃ x, pe.2 = .sent x) ∧
  (pendingAbort a pe.1 = true → ∃ t, pe.2 = .closed t .abort) ∧
  (lastAck a pe.1 = true → ourFinAcked a pe.1 = true → ∃ t, pe.2 = .closed t .finished) ∧
  (timeWait a pe.1 = true → twAnchor a pe.1 + 2 * mslMs ≤ pe.2.time →
    ∃ t, pe.2 = .closed t .timeWaitDone) ∧
  match pe.2 with
  | .sent x => SendOk net cfg a pe.1 x
  | .received x => RecvOk net cfg a pe.1 x
  | .cwndReduced _ | .closeRequested _ => True
  | .pathMtuReduced _ n | .pathMtuConfirmed _ n =>
      fixedHeaderLen ≤ n ∧ n ≤ maxSegmentLen net
  | .pathProbeRequested _ seq n =>
      let pathCfg := cfg.pathVersion net.version
      seq = (sndState a pe.1).nxt ∧ pathLimit pathCfg pe.1 < n ∧
      n ≤ pathCfg.initialPathLimit ∧ n ≤ maxSegmentLen net
  | .closed t c => CloseOk a pe.1 t c

theorem EventOk.recv_ok {net cfg a p x} (event : EventOk net cfg a (p, .received x)) :
    RecvOk net cfg a p x := by
  repeat first | exact event | replace event := event.2

theorem EventOk.sent_ok {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} {x : Tx} (event : EventOk net cfg a (p, .sent x)) : SendOk net cfg a p x := by
  obtain ⟨_, _, _, _, _, _, send⟩ := event
  exact send

theorem EventOk.sent_rules {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} {x : Tx} (event : EventOk net cfg a (p, .sent x)) : SendRules net cfg a p x := by
  obtain ⟨_, rules, _⟩ := event.sent_ok
  exact rules

theorem SendRules.syn_uses_iss {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} {x : Tx} (rules : SendRules net cfg a p x)
    (syn : x.seg.header.flags.syn = true) {iss : UInt32} (selected : (sndState a p).iss = some iss) :
    x.seg.header.seq = iss := by
  obtain ⟨_, _, _, synSequence, _⟩ := rules
  exact synSequence syn iss selected

/-- A non-reset segment sends its configured timestamp value. -/
theorem EventOk.sent_timestamp {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} {x : Tx} (event : EventOk net cfg a (p, .sent x))
    (notReset : x.seg.header.flags.rst = false) {timestamp : UInt32 × UInt32}
    (member : timestamp ∈ x.seg.tsValues) :
    timestamp.1 = cfg.tsValue net x.seg.header.srcPort x.seg.header.dstPort x.t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, timestamps, _⟩ := event.sent_rules
  rcases (timestamps _ member).1 with clock | reset
  · exact clock
  · rw [notReset] at reset
    cases reset.1

/-- Data octets sent by time `t`. -/
def bytesSent (tr : List Event) (t : Nat) : Nat :=
  (((txs tr).filter (·.t ≤ t)).map (·.seg.data.length)).sum

/- RFC 9293 §3.8.6.3, verbatim:

  A TCP endpoint SHOULD implement a delayed ACK (SHLD-18), but an ACK
  should not be excessively delayed; in particular, the delay MUST be
  less than 0.5 seconds (MUST-40).  An ACK SHOULD be generated for at
-/

/-- The ACK delay limit: "the delay MUST be less than 0.5 seconds"
(MUST-40, §3.8.6.3), in ms. -/
def ackDelayMs : Nat := 500

/- RFC 9293 §3.10.7.4, verbatim:

  o  When the TCP endpoint takes responsibility for delivering
     the data to the user, it must also acknowledge the receipt
     of the data.
-/

/- RFC 9293 §3.8.6.3, verbatim:

  A TCP endpoint SHOULD implement a delayed ACK (SHLD-18), but an ACK
  should not be excessively delayed; in particular, the delay MUST be
  less than 0.5 seconds (MUST-40).  An ACK SHOULD be generated for at
-/

/-- An arrival that advances RCV.NXT over accepted data or FIN requires an
ACK (RFC 9293 §3.10.7.4 seventh and eighth steps). This includes overlapping
segments, hole filling, and completion of a handshake that releases queued
SYN data (§3.10.7.2–§3.10.7.3). A bare SYN uses `demandedReply`. -/
def needsAck (a : Agreed) (p : List Event) (x : Rx) : Bool :=
  x.taken &&
  match receiveArrival a p (receiveState a p) x with
  | none => false
  | some q =>
    let before := ((receiveState a p).map (·.next)).getD (x.seg.header.seq + 1)
    lt32 before q.next

/-- The ACK covers all data and FIN made contiguous by this arrival,
including retained data released when the handshake completes (RFC 9293
§3.10.7.4 seventh and eighth steps). -/
def acksRx (a : Agreed) (p : List Event) (x : Rx) (t : Tx) : Bool :=
  t.seg.header.flags.ack && !t.seg.header.flags.rst &&
  match receiveArrival a p (receiveState a p) x with
  | none => false
  | some q => le32 q.next t.seg.header.ack

/- RFC 9293 §3.8.6.3, verbatim:

  A TCP endpoint SHOULD implement a delayed ACK (SHLD-18), but an ACK
  should not be excessively delayed; in particular, the delay MUST be
  less than 0.5 seconds (MUST-40).  An ACK SHOULD be generated for at
-/

/- RFC 5681 §4.2, verbatim:

  The delayed ACK algorithm specified in [RFC1122] SHOULD be used by a
  TCP receiver.  When using delayed ACKs, a TCP receiver MUST NOT
  excessively delay acknowledgments.  Specifically, an ACK SHOULD be
  generated for at least every second full-sized segment, and MUST be
  generated within 500 ms of the arrival of the first unacknowledged
  packet.
-/

/-- MUST-40 over the log: no entry comes 500 ms or more after a segment that
must be acknowledged unless an ACK for it went out within the 500 ms. -/
def AckDeadlinesOk (a : Agreed) (tr : List Event) : Prop :=
  ∀ i j r, i < j → tr[i]? = some (.received r) → needsAck a (tr.take i) r = true →
    (∃ e, tr[j]? = some e ∧ r.t + ackDelayMs ≤ e.time) →
    ∃ k t, i < k ∧ k < j ∧ tr[k]? = some (.sent t) ∧ t.t < r.t + ackDelayMs ∧ acksRx a (tr.take i) r t = true

/-- The window, in octets, a sent segment announces (RFC 7323 §2.2, §2.3). -/
def announcedWindow (a : Agreed) (p : List Event) (s : Segment) : Nat :=
  if s.isSyn then s.header.window.toNat else s.header.window.toNat * 2 ^ rcvShiftNow a p

/- RFC 5681 §4.2, verbatim:

  A TCP receiver MUST NOT generate more than one ACK for every incoming
  segment, other than to update the offered window as the receiving
  application consumes new data (see [RFC813] and page 42 of [RFC793]).
-/

/-- A sent <ACK> updates the offered window: it announces a window whose
right edge lies beyond every edge announced before. -/
def windowUpdate (a : Agreed) (p : List Event) (s : Segment) : Bool :=
  decide (0 < announcedWindow a p s) &&
  (sentAcks a p).all fun earlier =>
    match remainingWindow s.header.ack earlier with
    | some r => r.1 == s.header.ack && decide (r.2 < announcedWindow a p s)
    | none => true

/-- The bare ACKs sent in the log that are not window updates. -/
def acksSpent (a : Agreed) (tr : List Event) : Nat :=
  ((withPrefix tr).filter fun pe =>
    match pe.2 with
    | .sent t => bareAck a pe.1 t.seg && !windowUpdate a pe.1 t.seg
    | _ => false).length

/-- Remaining non-window-update bare ACK allowance in the current arrival
burst (`avail`), and whether an ACK (bare or piggybacked) has been sent since
the last incoming segment (`sentSinceRx`). When a piggybacked data/FIN+ACK is
sent, or when a new segment arrives after an ACK was sent, unused delayed-ACK
credits from earlier arrivals are cleared so ACK credits cannot be banked
across rounds (RFC 5681 §4.2). A segment whose reply the pacing withheld
(`Rx.replyWithheld`) gives no credit: an ACK for it would carry nothing new. -/
def ackAllowance (a : Agreed) (tr : List Event) : Nat × Bool :=
  (withPrefix tr).foldl (fun st pe =>
    match pe.2 with
    | .received r =>
      if r.replyWithheld then st else if st.2 then (1, false) else (st.1 + 1, false)
    | .sent t =>
      if bareAck a pe.1 t.seg then
        if 0 < st.1 then (st.1 - 1, true) else (0, true)
      else if t.seg.header.flags.ack && !t.seg.header.flags.rst && !t.seg.header.flags.syn &&
          !keepAliveForm (sndState a pe.1) t.seg then
        (0, true)
      else st
    | _ => st) (0, false)

/- RFC 5681 §4.2, verbatim:

  A TCP receiver MUST NOT generate more than one ACK for every incoming
  segment, other than to update the offered window as the receiving
  application consumes new data (see [RFC813] and page 42 of [RFC793]).
-/

/-- RFC 5681 §4.2: "A TCP receiver MUST NOT generate more than one ACK for
every incoming segment, other than to update the offered window as the
receiving application consumes new data". Up to every point of the log, the
bare ACKs sent that are not window updates are no more than the segments
received, and each such bare ACK spends an arrival in the current unacked
burst without banking unused delayed-ACK credits across earlier rounds. -/
def AckCountOk (a : Agreed) (tr : List Event) : Prop :=
  (∀ n, acksSpent a (tr.take n) ≤ (rxs (tr.take n)).length) ∧
  (∀ pe ∈ withPrefix tr, match pe.2 with
    | .sent t =>
      bareAck a pe.1 t.seg = true → windowUpdate a pe.1 t.seg = false →
        0 < (ackAllowance a pe.1).1
    | _ => True)

/- RFC 9293 §3.1, verbatim:

  Source Port:  16 bits

    The source port number.

  Destination Port:  16 bits

    The destination port number.
-/

/-- The port pair is fixed for one connection, reversing direction for
received segments (RFC 9293 §3.1; RFC 9293 §3.4.1: "A connection is defined by a
pair of sockets"). The network addresses are the
fixed `Network` argument; their order does not alter the checksum sum. -/
def ConnectionPortsOk (tr : List Event) : Prop :=
  let pairs := tr.filterMap fun e =>
    match e with
    | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
    | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
    | _ => none
  ∀ x ∈ pairs, ∀ y ∈ pairs, x = y

/-- A correct log: times in order, a timestamp clock that meets RFC 7323
§4.1 and §5.4 within `tolPpm` when timestamps are agreed (`a.tsOk`) and
actually sent (a connection that did not negotiate them follows none of
RFC 7323's timestamp rules), an ISN
clock and offset meeting RFC 9293 §3.4.1 when a SYN is sent (MUST-8,
`IsnClockOk`; MUST-9, `IsnKeyedOk`: F() is not the same for every secret,
and the timer is independent of the secret), the ACK deadline, at most one
ACK for each arrival (`AckCountOk`), and every entry correct after the ones
before it. The log is of this side with secret `secret`, so its
configuration is `cfgOf secret`. Unused clocks add no rule. -/
def ValidTrace {Secret : Type} (cfgOf : Secret → LocalConfig)
    (secret : Secret) (net : Network) (tolPpm : Nat)
    (a : Agreed) (tr : List Event) : Prop :=
  ConnectionPortsOk tr ∧ fixedHeaderLen ≤ (cfgOf secret).mmsR ∧ (cfgOf secret).mmsR ≤ maxSegmentLen net ∧
  (∀ cap, (cfgOf secret).maxSndWndCap = some cap →
    (sndState a tr).maxWnd ≤ cap ∧ cap ≤ 65535 * 2 ^ maxShift) ∧
  fixedHeaderLen ≤ ((cfgOf secret).pathVersion net.version).initialPathLimit ∧
  ((cfgOf secret).pathVersion net.version).initialPathLimit ≤ maxSegmentLen net ∧
  TimesOk tr ∧
  (a.tsOk = true →
    (txs tr).any (fun t => t.seg.tsValues.any (fun q => !t.seg.header.flags.rst || q.1 != 0)) = true →
    TsClockOk (cfgOf secret).clock tolPpm (bytesSent tr) mslMs) ∧
  (!(ourSyns tr).isEmpty = true → IsnClockOk (cfgOf secret).isnClock tolPpm ∧ IsnKeyedOk cfgOf) ∧
  AckDeadlinesOk a tr ∧ AckCountOk a tr ∧
  ∀ pe ∈ withPrefix tr, EventOk net (cfgOf secret) a pe

/-- A segment fit to send after the log `tr`: the log with it appended is
correct. -/
def ValidOutgoing {Secret : Type} (cfgOf : Secret → LocalConfig)
    (secret : Secret) (net : Network) (tolPpm : Nat)
    (a : Agreed) (tr : List Event) (x : Tx) : Prop :=
  ValidTrace cfgOf secret net tolPpm a (tr ++ [.sent x])

/-- A complete log, with nothing left to do: correct, no reply still owed,
no reset of this side's own still waiting for the connection to be deleted,
every segment that needed an ACK acknowledged within 500 ms or the
connection over within that time, and no deletion still to come: a
connection in LAST-ACK whose FIN is acknowledged, or in TIME-WAIT, has
been deleted ("delete the TCB, enter the CLOSED state", §3.10.7.4 LAST-ACK;
"If the time-wait timeout expires on a connection, delete the TCB",
§3.10.8). -/
def ValidFinishedTrace {Secret : Type} (cfgOf : Secret → LocalConfig)
    (secret : Secret) (net : Network) (tolPpm : Nat)
    (a : Agreed) (tr : List Event) : Prop :=
  ValidTrace cfgOf secret net tolPpm a tr ∧ owedReplies a tr = [] ∧ pendingAbort a tr = false ∧
  (∀ i r, tr[i]? = some (.received r) → needsAck a (tr.take i) r = true →
    (∃ k t, i < k ∧ tr[k]? = some (.sent t) ∧ t.t < r.t + ackDelayMs ∧ acksRx a (tr.take i) r t = true) ∨
    (∃ k e, i < k ∧ tr[k]? = some e ∧ e.time < r.t + ackDelayMs ∧ ended (tr.take (k + 1)) = true)) ∧
  (((lastAck a tr && ourFinAcked a tr) || timeWait a tr) = true → ended tr = true)

/- RFC 9293 §3.10.7.2, verbatim:

      -  Set RCV.NXT to SEG.SEQ+1, IRS is set to SEG.SEQ, and any other
         control or text should be queued for processing later.  ISS
         should be selected and a SYN segment sent of the form:

            <SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>
-/

/- RFC 9293 §3.10.7.3, verbatim:

         o  If SEG.ACK =< ISS or SEG.ACK > SND.NXT, send a reset (unless
            the RST bit is set, if so drop the segment and return)

               <SEQ=SEG.ACK><CTL=RST>

         o  and discard the segment.  Return.
      [...]
      -  If SND.UNA > ISS (our SYN has been ACKed), change the
         connection state to ESTABLISHED, form an ACK segment

            <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>

      -  and send it.
      [...]
      -  Otherwise, enter SYN-RECEIVED, form a SYN,ACK segment

            <SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>

      -  and send it.
-/

/- RFC 9293 §3.10.7.4, verbatim:

         o  If an incoming segment is not acceptable, an acknowledgment
            should be sent in reply (unless the RST bit is set, if so
            drop the segment and return):

            <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>
-/

/-- The peer completes the handshake after a SYN-ACK of ours was sent. -/
def acknowledgesRetry (a : Agreed) (p : List Event) (x : Rx) : Prop :=
  entersEstablished a p x = true ∧ (ourSyns p).any (·.isSynAck) = true

/-- The replies of §3.10.7 (`owedReplies`) over an endless run `r` of this
side (`r n` its n-th entry): the segment processing above forms each one
"and send[s] it". An owed reply requires a later send or the end of the
connection. An already-sent handshake can also complete while its repeat is due. `EventOk` makes that segment the oldest reply owed
(`SendRules`), or this side's own reset of §3.10.5, which the deletion of
the connection must follow (`pendingAbort`). A complete log meets the same
obligation by owing nothing at its end (`ValidFinishedTrace`). A run whose
clock stops is not a run of the endpoint, so the premise asks that time
grows without bound. -/
def RepliesSent (a : Agreed) (r : Nat → Event) : Prop :=
  let pre (n : Nat) : List Event := (List.range n).map r
  (∀ t, ∃ n, t ≤ (r n).time) →
  ∀ n, owedReplies a (pre n) ≠ [] →
    (∃ k x, n ≤ k ∧ r k = .sent x ∧
      match owedReplies a (pre k) with
      | q :: _ => ReplyOk a (pre k) x.seg q
      | [] => False) ∨
    (∃ k, n ≤ k ∧ ended (pre k) = true) ∨
    (∃ k x, n ≤ k ∧ r k = .received x ∧ (owedReplies a (pre k)).head? = some .synAck ∧
      acknowledgesRetry a (pre k) x)

/- RFC 9293 §3.6.1, verbatim:

  When a connection is closed actively, it MUST linger in the TIME-WAIT
  state for a time 2xMSL (Maximum Segment Lifetime) (MUST-13).
  However, it MAY accept a new SYN from the remote TCP endpoint to
  reopen the connection directly from TIME-WAIT state (MAY-2), if it:

  (1)  assigns its initial sequence number for the new connection to be
       larger than the largest sequence number it used on the previous
       connection incarnation, and

  (2)  returns to TIME-WAIT state if the SYN turns out to be an old
       duplicate.
-/

/-- MAY-2 condition (1): a connection reopened from TIME-WAIT "assigns its
initial sequence number for the new connection to be larger than the
largest sequence number it used on the previous connection incarnation". -/
def ReopenIsnOk (a : Agreed) (old : List Event) (newIss : UInt32) : Prop :=
  lt32 ((sndState a old).nxt - 1) newIss = true

/- RFC 9293 §3.6.1, verbatim:

  When a connection is closed actively, it MUST linger in the TIME-WAIT
  state for a time 2xMSL (Maximum Segment Lifetime) (MUST-13).
  However, it MAY accept a new SYN from the remote TCP endpoint to
  reopen the connection directly from TIME-WAIT state (MAY-2), if it:

  (1)  assigns its initial sequence number for the new connection to be
       larger than the largest sequence number it used on the previous
       connection incarnation, and

  (2)  returns to TIME-WAIT state if the SYN turns out to be an old
       duplicate.

  When the TCP Timestamp Options are available, an improved algorithm
  is described in [40] in order to support higher connection
  establishment rates.  This algorithm for reducing TIME-WAIT is a Best
  Current Practice that SHOULD be implemented since Timestamp Options
  are commonly used, and using them to reduce TIME-WAIT provides
  benefits for busy Internet servers (SHLD-4).
-/

/-- RFC 6191 §2: "the phrase "TCP Timestamps would be enabled for the new
incarnation for the connection" means that the incoming SYN segment contains a
TCP Timestamps option (i.e., the client has enabled TCP Timestamps), and that
the SYN/ACK segment that would be sent in response to it would also contain a
Timestamps option (i.e., the server has enabled TCP Timestamps)."

`old` ends with the SYN it reopened on. The new incarnation uses
Timestamps exactly when the SYN carries them and the local offer was enabled
at that arrival. -/
def ReopenTsForNewOk (old : List Event) (aNew : Agreed) : Prop :=
  ∀ x, old.getLast? = some (.received x) →
    aNew.tsOk = (x.d.timestampOffer && !x.seg.tsValues.isEmpty)

/-- MAY-2 over the two incarnations (RFC 9293 §3.6.1): a connection "MAY
accept a new SYN from the remote TCP endpoint to reopen the connection
directly from TIME-WAIT state (MAY-2), if it: (1) assigns its initial sequence
number for the new connection to be larger than the largest sequence number
it used on the previous connection incarnation, and (2) returns to
TIME-WAIT state if the SYN turns out to be an old duplicate."

`old` is the log of the incarnation in TIME-WAIT; its last entry is the SYN,
taken with `RxAction.reopen`. `opened` is the log of the incarnation that SYN
opens, and starts with the same arrival. `rest` is what this side then does
on the same connection once `opened` has ended.

* Both logs are correct, and `opened` starts with the SYN that ended `old`.
* (1): the ISS of `opened` meets `ReopenIsnOk` against `old`.
* (2): the SYN turns out to be an old duplicate when the peer answers the
  <SYN,ACK> with a reset and the new incarnation, in SYN-RECEIVED after its
  passive open, goes back (`RxAction.toListen`; §3.5, "Recovery from Old
  Duplicate SYN"). The connection is then in TIME-WAIT again: `rest`
  continues `old` as if the SYN had not arrived, so the 2 MSL of MUST-13
  still run from the old timer (`CloseOk`, `twAnchor`), and a
  retransmitted FIN is still acknowledged.
* RFC 6191 §2, "TCP Timestamps would be enabled for the new incarnation"
  means "that the incoming SYN segment contains a TCP Timestamps option ...
  and that the SYN/ACK segment that would be sent in response to it would
  also contain a Timestamps option". The new incarnation uses the local
  offer observed at the reopening arrival (`ReopenTsForNewOk`). -/
def ReopenOk {Secret : Type} (cfgOf : Secret → LocalConfig)
    (secret : Secret) (net : Network) (tolPpm : Nat)
    (aOld : Agreed) (old : List Event) (aNew : Agreed) (opened rest : List Event) : Prop :=
  ValidTrace cfgOf secret net tolPpm aOld old ∧
  ValidTrace cfgOf secret net tolPpm aNew opened ∧
  (∃ x y tail, old.getLast? = some (.received x) ∧ x.d.action = .reopen ∧
    opened = .received y :: tail ∧ y.t = x.t ∧ y.bytes = x.bytes ∧ y.arrival = x.arrival) ∧
  (∀ iss, (sndState aNew opened).iss = some iss → ReopenIsnOk aOld old iss) ∧
  (((∃ z, opened.getLast? = some (.received z) ∧ z.d.action = .toListen) ∨
    (∃ t, opened.getLast? = some (.closed t .toListenTimeout))) →
    ValidTrace cfgOf secret net tolPpm aOld (old.dropLast ++ rest) ∧
    ∀ last, opened.getLast? = some last → ∀ e ∈ rest, last.time ≤ e.time) ∧
  ReopenTsForNewOk old aNew


end TcpProtoSpec
