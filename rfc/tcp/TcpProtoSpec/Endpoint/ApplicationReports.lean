import TcpProtoSpec.Endpoint.Ecn
import TcpProtoSpec.Endpoint.RecoveryBounds
import TcpProtoSpec.Endpoint.WindowProbes

namespace TcpProtoSpec

variable {Message : Type}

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
passive one goes back to LISTEN, `RxAction.toListen`). In TIME-WAIT both FINs
are acknowledged, so the connection "closed normally" (§3.6, MUST-12);
§3.10.7.4 deletes the TCB there and names no signal. Else it is an abort: in
CLOSING and LAST-ACK this side's FIN may not have arrived. -/
def resetReport (a : Agreed) (p : List Event) : Report :=
  if phase a p = .synReceived then .refused
  else if timeWait a p then .closedNormally
  else .aborted

/-- RFC 9293 §3.6: "If the local TCP connection is closed by the remote side
due to a FIN or RST received from the remote side, then the local
application MUST be informed whether it closed normally or was aborted
(MUST-12)." A reset by the peer's <RST> is reported as an abort, as
"connection refused" in SYN-RECEIVED after an active OPEN (§3.10.7.4), or as a
normal close in TIME-WAIT (`resetReport`); the deletion that ends the FIN handshake (LAST-ACK,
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

/-- Whether the configured user timeout has elapsed at time `t` on a segment that
is outstanding, or that the layer below put off, and whose zero-window probes are
not being answered (RFC 9293 §3.10.8, §3.8.6.1 MUST-37). It is measured from
`rtoStallSince`: from when the segment was first handed to the layer below,
and anew from an ACK that makes progress; while the peer's window is closed, from
the first probe that it has not answered. A listener's
half-open connection (`relistens`) waits until its <SYN,ACK> has timed out
once (`0 < retransmissionTimeouts`; see `DEVIATIONS.md`). -/
def userTimeoutExpiredAt (a : Agreed) (pre : List (Entry Message)) (t : Nat) : Bool :=
  (!probesAnswered a (proj pre) &&
  match userTimeoutNow pre, earliestRtoPosition a pre with
  | some ms, some y =>
    (!relistens a (proj pre) || decide (0 < retransmissionTimeouts a pre y)) &&
    match rtoStallSince a pre y with
    | some f => decide (f + ms ≤ t)
    | none => false
  | _, _ => false) ||
  (windowWaits a pre && !windowProbesAnswered a pre &&
    (userTimeoutNow pre).any fun ms => (windowProbes a pre).2.2.any fun f => decide (f + ms ≤ t))

/-- RFC 9293 §3.10.8 (USER TIMEOUT): once `f + ms ≤ t` at a timer expiry with
a segment outstanding or put off and probes unanswered, the connection MUST abort
immediately in that response (`.wire (.closed _ .timeout)` with no
intervening retransmission) and signal `Report.userTimeout`. Likewise, a
user-timeout deletion `.wire (.closed t .timeout)` signals `Report.userTimeout`
in its response. -/
def UserTimeoutOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  (∀ i t, (tr[i]? = some (.timerExpired t) ∨ tr[i]? = some (.probeExpired t)) →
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
        ∃ j te, j < i ∧ (tr[j]? = some (.timerExpired te) ∨ tr[j]? = some (.probeExpired te)) ∧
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

end TcpProtoSpec
