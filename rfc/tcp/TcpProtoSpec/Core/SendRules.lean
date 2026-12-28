import TcpProtoSpec.Core.RecvReply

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

/-- This side may reset the connection itself, with
`<SEQ=SND.NXT><CTL=RST>`: in SYN-RECEIVED, ESTABLISHED, FIN-WAIT-1,
FIN-WAIT-2 and CLOSE-WAIT (§3.10.5 ABORT); in CLOSING, LAST-ACK and
TIME-WAIT ABORT deletes the connection without a reset. -/
def abortMayRst (a : Agreed) (p : List Event) : Bool :=
  synced a p && !closing a p && !lastAck a p && !timeWait a p

/-- The last entry is an <RST> this side sent of its own accord, not as an
owed reply, so the connection must now be deleted (§3.10.5: "Send a reset
segment ... Delete the TCB, enter CLOSED state, and return"). An <RST> is
the owed reply only when the oldest reply owed is a reset and the <RST> has
the form `RstFormOk` gives that reset; any other <RST> is this side's own,
also while a reply is owed, which §3.10.5 flushes ("all segments queued for
transmission (except for the RST formed above) ... should be flushed"). -/
def pendingAbort (a : Agreed) (p : List Event) : Bool :=
  match p.getLast? with
  | some (.sent t) =>
    t.seg.header.flags.rst &&
    !((owedReplies a p.dropLast).any fun q =>
      match q with
      | .rst o => decide (RstFormOk o t.seg)
      | _ => false)
  | _ => false


/-! ## Sending rules -/

/-- The peer's initial <SYN> carried an option: `p` holds for it. -/
def peerInitialSynHas (tr : List Event) (p : Segment → Bool) : Bool :=
  match peerInitialSyn tr with
  | some s => p s
  | none => false

/- RFC 7323 §2.4, verbatim:

  2.4.  Addressing Window Retraction

     When a non-zero scale factor is in use, there are instances when a
     retracted window can be offered -- see Appendix F for a detailed
     example.  The end of the window will be on a boundary based on the
     granularity of the scale factor being used.  If the sequence number
     is then updated by a number of bytes smaller than that granularity,
     the TCP will have to either advertise a new window that is beyond
     what it previously advertised (and perhaps beyond the buffer) or will
     have to advertise a smaller window, which will cause the TCP window
     to shrink.  Implementations MUST ensure that they handle a shrinking
     window, as specified in Section 4.2.2.16 of [RFC1122].

     For the receiver, this implies that:

     1)  The receiver MUST honor, as in window, any segment that would
         have been in window for any <ACK> sent by the receiver.

     2)  When window scaling is in effect, the receiver SHOULD track the
         actual maximum window sequence number (which is likely to be
         greater than the window announced by the most recent <ACK>, if
         more than one segment has arrived since the application consumed
         any data in the receive buffer).

     On the sender side:

     3)  The initial transmission MUST be within the window announced by
         the most recent <ACK>.

     4)  On first retransmission, or if the sequence number is out of
         window by less than 2^Rcv.Wind.Shift, then do normal
         retransmission(s) without regard to the receiver window as long
         as the original segment was in window when it was sent.

     5)  Subsequent retransmissions MAY only be sent if they are within
         the window announced by the most recent <ACK>.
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

/-- The FINs this side sent, oldest first: whether the sequence number of
each lay within the peer's window when it was sent. -/
def finSends (a : Agreed) (p : List Event) : List Bool :=
  (withPrefix p).filterMap fun pe =>
    match pe.2 with
    | .sent t =>
      if t.seg.header.flags.fin && !t.seg.header.flags.rst then
        some (match peerAckWindow a pe.1 with
          | none => false
          | some (ak, w) => decide ((finSeqOf t.seg - ak).toNat < w))
      else none
    | _ => none

/-- The sequence number `y` of a FIN is within the peer's window. "The
range of new sequence numbers that may be emitted by a TCP implementation
lies between SND.NXT and SND.UNA + SND.WND - 1" (RFC 9293 §4, "send window"),
and a FIN takes a sequence number (§3.4). The cases are those of a data octet
(`DataWindowOk`): in the window; at SND.UNA into a zero window when it was
sent before (the retransmission timer's); or sent again without regard to the window, when its original was
in window and this is the first retransmission or it lies out of window by
less than 2^Rcv.Wind.Shift (RFC 7323 §2.4 rules 4 and 5).

Before a window has been set none bounds it: §3.10.4 forms the FIN of a
CLOSE in SYN-RECEIVED, and §3.10.7.4 sets SND.WND with the ACK of the SYN. -/
def FinWindowOk (a : Agreed) (p : List Event) (y : UInt32) : Prop :=
  match peerAckWindow a p with
  | none => True
  | some (ak, w) =>
    let off := (y - ak).toNat
    let distance := if off < w then 0
      else if lt32 y ak then (ak - y).toNat
      else off - w + 1
    off < w ∨ (w = 0 ∧ off = 0 ∧ finSends a p ≠ []) ∨
    ((finSends a p).head? = some true ∧
      ((finSends a p).length = 1 ∨ distance < 2 ^ sndShiftNow a p))

/-- Every data octet of `s`, and its FIN (`FinWindowOk`), is within the
peer's window (RFC 7323 §2.4):

* an initial transmission within the window of the most recent <ACK>
  (rule 3);
* a retransmission without regard to the window if its original was in
  window when it was sent, and it is the first retransmission or out of
  window by less than 2^Rcv.Wind.Shift (rule 4). The rule is about the
  receiver's retracted window, whose end "will be on a boundary based on
  the granularity of the scale factor being used": the Rcv.Wind.Shift it
  names is the data receiver's, which this sender holds as Snd.Wind.Shift
  (§2.3: the peer's shift.cnt is stored in Snd.Wind.Shift);
* other retransmissions only within that window (rule 5);
* into a zero window, the octet at SND.UNA sent before, again (the
  retransmission timer, RFC 6298 (5.4)). No new octet goes into a zero
  window: its probe is an empty segment (`isWindowProbe`, `DEVIATIONS.md`).

Before a window has been set there is none, and data may go only in a SYN
segment. Reset diagnostic text is outside stream flow control (§3.5.3). -/
def DataWindowOk (a : Agreed) (p : List Event) (s : Segment) : Prop :=
  if keepAliveForm (sndState a p) s then True else
  s.header.flags.rst = false →
  (∀ i < s.data.length,
    let y := s.firstDataSeq + UInt32.ofNat i
    match peerAckWindow a p with
    | none => s.header.flags.syn = true
    | some (ak, w) =>
      let off := (y - ak).toNat
      let distance := if off < w then 0
        else if lt32 y ak then (ak - y).toNat
        else off - w + 1
      off < w ∨ (w = 0 ∧ off = 0 ∧ sentBefore a p y = true) ∨
      (sentBefore a p y = true ∧ OrigInWindow a p y ∧
        (sendCount a p y = 1 ∨ distance < 2 ^ sndShiftNow a p))) ∧
  (s.header.flags.fin = true → FinWindowOk a p (finSeqOf s))

/-
RFC 9293 §3.8.6, verbatim:

  A TCP receiver SHOULD NOT shrink the window, i.e., move the right
  window edge to the left (SHLD-14).  However, a sending TCP peer MUST
  be robust against window shrinking, which may cause the "usable
  window" (see Section 3.8.6.2.1) to become negative (MUST-34).

  If this happens, the sender SHOULD NOT send new data (SHLD-15), but
  SHOULD retransmit normally the old unacknowledged data between
  SND.UNA and SND.UNA+SND.WND (SHLD-16).  The sender MAY also
  retransmit old data beyond SND.UNA+SND.WND (MAY-7), but SHOULD NOT
  time out the connection if data beyond the right window edge is not
  acknowledged (SHLD-17).  If the window shrinks to zero, the TCP
  implementation MUST probe it in the standard way (described below)
  (MUST-35).

RFC 9293 §3.8, verbatim:

  The window sent in each segment indicates the range of sequence
  numbers the sender of the window (the data receiver) is currently
  prepared to accept.
-/

/-
The window a segment offers is the range SEG.ACK to SEG.ACK + SEG.WND
(scaled by Snd.Wind.Shift, RFC 7323 §2.3). The right edge is where the peer
says its buffer ends. §3.8.6 allows the peer to move that edge left (a shrink)
and then forgives a sender whose data already sits past it. It never lets a
sender put data past an edge the peer did not offer.

`DataWindowOk` judges sends against SND.UNA + SND.WND, with SND.WND kept by
the literal update rule of §3.10.7.4: SND.WND is taken only from a segment
that passes the SND.WL1/SND.WL2 test. An ACK that advances SND.UNA on a
segment that fails that test (SEG.SEQ < SND.WL1) moves SND.UNA and keeps
SND.WND, so SND.UNA + SND.WND slides right by the octets acknowledged, to a
point no segment of the peer offered. `OfferedEdgeOk` is the rule that
catches it: every data octet sent, and the FIN, lies before the highest right
edge any processed, acceptable ACK of the peer offered so far.

Which segments offer an edge: every processed segment with ACK whose SEG.ACK
is acceptable for a window update (SND.UNA =< SEG.ACK =< SND.NXT,
§3.10.7.4), whether or not it passes the SND.WL1/SND.WL2 test, since the
test only orders updates and does not make the peer's offer untrue; and, in a
simultaneous open, the peer's processed initial SYN, which sets SND.WND from
SND.UNA (§3.10.7.3 fourth check). The highest such edge is the largest in
sequence order (`lt32`): offered edges only move right as the peer's ACK
advances, and the rule needs no more than that maximum.

The effective send window is measured from SND.UNA to the last adopted
edge SND.WL2 + SND.WND. An accepted shrink moves this edge left, while a
stale ACK retains it. Its width is sub0(edge, SND.UNA), kept step by step
(`SndState.effWnd`, `effectiveWindow`).
Before our SYN is acknowledged, an initial SYN's header ACK is not an
acknowledgment of our sequence space: its unscaled window starts at SND.UNA. `DataWindowOk` and `peerAckWindow` keep the
literal §3.10.7.4 window as a separate check.

Exceptions, both from the RFC:

* A keep-alive (§3.8.4) sits at SND.NXT - 1, already sent; the probe of a
  closed window (§3.8.6.1, `isWindowProbe`) has the same form.
* Resets carry no stream data (§3.5.3).

`DataWindowOk` exempts both the same way.

Retransmissions need no exception: an octet sent before was before the
highest edge then, and the highest edge never moves left. That is what makes
MAY-7 ("retransmit old data beyond SND.UNA+SND.WND") consistent with this
rule after the peer shrank its window.
-/

/-- The right edge one log entry offers, if any: SEG.ACK + SEG.WND (scaled)
of a processed ACK with SND.UNA =< SEG.ACK =< SND.NXT, or SND.UNA + SEG.WND
(unscaled) of a processed initial SYN in a simultaneous open, the same
segments and windows `sndStep` considers, before its SND.WL1/SND.WL2 test. -/
def offeredEdge (a : Agreed) (pe : List Event × Event) : Option UInt32 :=
  let st := sndState a pe.1
  match pe.2 with
  | .received r =>
    if r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome then
      let ak := r.seg.header.ack
      if le32 st.una ak && le32 ak st.nxt then
        some (ak + UInt32.ofNat (peerWindow r.seg (sndShiftNow a pe.1)))
      else none
    else if r.d.action == .process && r.seg.isInitialSyn && st.iss.isSome && st.wnd.isNone then
      some (st.una + UInt32.ofNat (peerWindow r.seg 0))
    else none
  | _ => none

/-- An `if` is its `else` or its `then` branch. -/
private theorem ite_eq_else_or_then {α : Type} (c : Prop) [Decidable c] (x y : α) :
    (if c then x else y) = y ∨ (if c then x else y) = x := by
  by_cases h : c
  · exact Or.inr (ite_eq_left h)
  · exact Or.inl (ite_eq_right h)

/-- A usable processed ACK leaves UNA at its ACK number, whether or not
its window passes the update ordering test. Its offered edge therefore has
exactly the received width relative to post-ACK UNA. The window tuple is
either retained or replaced with that same ACK and width. -/
theorem offeredEdge_received_post_una (a : Agreed) (p : List Event) (r : Rx)
    (processed : r.d.action = .process) (ack : r.seg.header.flags.ack = true)
    (selected : (sndState a p).iss.isSome = true)
    (lower : le32 (sndState a p).una r.seg.header.ack = true)
    (upper : le32 r.seg.header.ack (sndState a p).nxt = true) :
    let before := sndState a p
    let after := sndStep a before (p, .received r)
    let width := peerWindow r.seg (sndShiftNow a p)
    after.una = r.seg.header.ack ∧
      offeredEdge a (p, .received r) = some (after.una + UInt32.ofNat width) ∧
      (after.wnd = before.wnd ∨
        after.wnd = some (r.seg.header.seq, after.una, width)) := by
  dsimp only
  have una :
      (if lt32 (sndState a p).una r.seg.header.ack &&
          le32 r.seg.header.ack (sndState a p).nxt then
        r.seg.header.ack else (sndState a p).una) = r.seg.header.ack := by
    by_cases equal : (sndState a p).una = r.seg.header.ack
    · simp [equal]
    · have forward : lt32 (sndState a p).una r.seg.header.ack = true := by
        simpa [le32, equal] using lower
      simp [forward, upper]
  have post : (sndStep a (sndState a p) (p, .received r)).una = r.seg.header.ack := by
    simpa [sndStep, processed, ack, selected] using una
  refine ⟨post, ?_, ?_⟩
  · rw [post]
    simp [offeredEdge, processed, ack, selected, lower, upper]
  · rw [post]
    simp only [sndStep, processed, beq_self_eq_true, ack, selected,
      Bool.true_and, Bool.and_true, ↓reduceIte, lower, upper]
    exact ite_eq_else_or_then _ _ _

/-- For an ordinary ACK the post-ACK offer uses the actual scaled window
field. A SYN's unscaled window is handled by the preceding general fact. -/
theorem offeredEdge_received_scaled (a : Agreed) (p : List Event) (r : Rx)
    (processed : r.d.action = .process) (ack : r.seg.header.flags.ack = true)
    (notSyn : r.seg.header.flags.syn = false)
    (selected : (sndState a p).iss.isSome = true)
    (lower : le32 (sndState a p).una r.seg.header.ack = true)
    (upper : le32 r.seg.header.ack (sndState a p).nxt = true) :
    offeredEdge a (p, .received r) =
      some ((sndStep a (sndState a p) (p, .received r)).una +
        UInt32.ofNat (r.seg.header.window.toNat * 2 ^ sndShiftNow a p)) := by
  have offered := (offeredEdge_received_post_una a p r processed ack selected lower upper).2.1
  simpa [peerWindow, Segment.isSyn, notSyn] using offered

/-- If this actual ACK changes the adopted tuple, its new edge is exactly
the same candidate already measured from post-ACK UNA. -/
theorem offeredEdge_received_adopted (a : Agreed) (p : List Event) (r : Rx)
    (processed : r.d.action = .process) (ack : r.seg.header.flags.ack = true)
    (selected : (sndState a p).iss.isSome = true)
    (lower : le32 (sndState a p).una r.seg.header.ack = true)
    (upper : le32 r.seg.header.ack (sndState a p).nxt = true)
    (changed : (sndStep a (sndState a p) (p, .received r)).wnd ≠ (sndState a p).wnd) :
    (sndStep a (sndState a p) (p, .received r)).wnd =
      some (r.seg.header.seq, (sndStep a (sndState a p) (p, .received r)).una,
        peerWindow r.seg (sndShiftNow a p)) := by
  exact (offeredEdge_received_post_una a p r processed ack selected lower upper).2.2.resolve_left changed

/-- The larger of two edges in sequence order. -/
def laterEdge (e : Option UInt32) (c : Option UInt32) : Option UInt32 :=
  match e, c with
  | none, c => c
  | some e, none => some e
  | some e, some c => some (if lt32 e c then c else e)

/-- The highest right edge the peer has offered after the log. -/
def maxOfferedEdge (a : Agreed) (tr : List Event) : Option UInt32 :=
  (withPrefix tr).foldl (fun e pe => laterEdge e (offeredEdge a pe)) none

/-- The effective send window (`effectiveWindow`) is zero: the last adopted
edge is not ahead of SND.UNA. This is the one zero-window test the engine's
observers read (zero-window probes, the zero-window regime of the
retransmission timer); `peerAckWindow` stays the literal §3.10.7.4 window. -/
def adoptedZero (a : Agreed) (tr : List Event) : Bool :=
  (effectiveWindow a tr).any fun (_, w) => w == 0

/-- SEG.SEQ of a segment that takes no sequence number, an acknowledgment
alone or the <RST> of an ABORT: SND.NXT ("<SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>",
RFC 9293 §3.10.7.4), and SND.UNA while the effective window is zero. There
§3.4 accepts a segment of length 0 only at "SEG.SEQ = RCV.NXT", so one past
a probe's octet, a FIN or text the peer did not take would be dropped
(`DEVIATIONS.md`). -/
def emptySeq (a : Agreed) (p : List Event) : UInt32 :=
  let st := sndState a p
  if st.synAcked && adoptedZero a p then st.una else st.nxt

/-- A zero-window probe judged on the effective window (RFC 9293 §3.8.6.1):
one octet, or the FIN alone, at SND.UNA, sent while the effective width is 0. -/
def isEffProbe (a : Agreed) (tr : List Event) (s : Segment) : Bool :=
  (s.data.length == 1 || (s.data.length == 0 && s.header.flags.fin)) &&
    s.firstDataSeq == (sndState a tr).una && adoptedZero a tr

/-- A processed ACK after which the effective send window is open, its width
above 0 (`adoptedZero` false), with `pre` the log before it. The probes of a
closed window, and the answers to them, end there: when the window closes
again, only an ACK after a probe sent since answers (RFC 9293 §3.8.6.1). -/
def opensWindow (a : Agreed) (pre : List Event) (e : Event) : Bool :=
  match e with
  | .received r => r.seg.header.flags.ack && r.d.action == .process && !adoptedZero a (pre ++ [e])
  | _ => false

/-- RFC 9293 §3.8, §3.8.6: every data octet of a sent segment, and its FIN,
lies before the highest right edge the peer has offered. Retransmissions of
octets before the edge pass as any octet before it. Keep-alives, window
probes (both `keepAliveForm`) and resets are exempt as in `DataWindowOk`.
Before the peer offered any window there is no edge, and `DataWindowOk` alone
governs (data only on a SYN). A FIN sent then (CLOSE in SYN-RECEIVED) lies at
the first edge when the ACK of our SYN offers a zero window: the retransmission
timer sends it again there (RFC 6298 (5.4)), at SND.UNA. -/
def OfferedEdgeOk (a : Agreed) (p : List Event) (s : Segment) : Prop :=
  if keepAliveForm (sndState a p) s then True else
  s.header.flags.rst = false →
  match maxOfferedEdge a p with
  | none => True
  | some e =>
    (∀ i < s.data.length, lt32 (s.firstDataSeq + UInt32.ofNat i) e = true) ∧
    (s.header.flags.fin = true → peerAckWindow a p ≠ none →
      lt32 (finSeqOf s) e = true ∨
        (finSeqOf s = (sndState a p).una ∧ adoptedZero a p = true ∧ finSends a p ≠ []))

/- RFC 9293 §3.4, verbatim:

  duplicate detection in the presence of retransmission.  The numbering
  scheme of octets within a segment is as follows: the first data octet
  immediately following the header is the lowest numbered, and the
  following octets are numbered consecutively.
-/

/-- Retransmissions preserve their data, new data extends SND.NXT, and FIN
fixes the end of the byte stream (RFC 9293 §3.1, §3.4, §3.6).
Reset diagnostic text is not stream data (§3.5.3).
The outstanding queue is retired by cumulative ACKs, so a wrapped sequence
number can subsequently carry new data. -/
def SendSequenceOk (a : Agreed) (p : List Event) (s : Segment) : Prop :=
  if keepAliveForm (sndState a p) s then True else
  s.header.flags.rst = false →
  (s.header.flags.syn = true → s.header.flags.fin = false) ∧
  (∀ i < s.data.length,
    let y := s.firstDataSeq + UInt32.ofNat i
    (match (sentOctets a p).find? (fun h => h.seq == y) with
     | some h => s.data.getD i 0 = h.value
     | none => (sndState a p).iss = none ∨
         inRange32 (sndState a p).nxt s.data.length y = true) ∧
    (∀ f, ourFinSeq p = some f → lt32 y f = true)) ∧
  (s.header.flags.fin = true →
    match ourFinSeq p with
    | some f => finSeqOf s = f
    | none => le32 (sndState a p).nxt (finSeqOf s) = true)

/- RFC 9293 §3.2, verbatim:

  value is limited by the IP reassembly limit.  This field may be
  sent in the initial connection request (i.e., in segments with the
  SYN control bit set) and MUST NOT be sent in other segments (MUST-
  65).  If this option is not used, any segment size is allowed.  A
-/

/- RFC 9293 §3.7.1, verbatim:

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
-/

/- RFC 2018 §2, verbatim:

  This two-byte option may be sent in a SYN by a TCP that has been
  extended to receive (and presumably process) the SACK option once the
  connection has opened.  It MUST NOT be sent on non-SYN segments.
-/

/- RFC 2018 §4, verbatim:

  permitted circumstances.  If the data receiver has not received a
  SACK-Permitted option for a given connection, it MUST NOT send SACK
  options on that connection.
-/

/- RFC 9293 §3.8.5, verbatim:

  The urgent pointer MUST point to the sequence number of the octet
  following the urgent data (MUST-62).
-/

/- RFC 3168 §6.1.1, verbatim:

  * If a host has received an ECN-setup SYN packet, then it MAY send
    an ECN-setup SYN-ACK packet.  Otherwise, it MUST NOT send an
-/

/- RFC 3168 §6.1.4, verbatim:

  6.1.4.  Congestion on the ACK-path

     For the current generation of TCP congestion control algorithms, pure
     acknowledgement packets (e.g., packets that do not contain any
     accompanying data) MUST be sent with the not-ECT codepoint.  Current
     TCP receivers have no mechanisms for reducing traffic on the ACK-path
     in response to congestion notification.  Mechanisms for responding to
     congestion on the ACK-path are areas for current and future research.
     (One simple possibility would be for the sender to reduce its
     congestion window when it receives a pure ACK packet with the CE
     codepoint set). For current TCP implementations, a single dropped ACK
     generally has only a very small effect on the TCP's sending rate.
-/

/- RFC 3168 §6.1.6, verbatim:

  When the TCP data receiver advertises a zero window, the TCP data
  sender sends window probes to determine if the receiver's window has
  increased.  Window probe packets do not contain any user data except
  for the sequence number, which is a byte.  If a window probe packet
  is dropped in the network, this loss is not detected by the receiver.
  Therefore, the TCP data sender MUST NOT set either an ECT codepoint
  or the CWR bit on window probe packets.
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
-/

/-- The rules a generated segment `x` must meet after the log `p`, beyond its
encoding.

* Replies (RFC 9293 §3.5.2, §3.10.7): while a reply is owed, the segment is
  that reply (`ReplyOk`), or this side's own reset: the application may
  ABORT at any time, and RFC 9293 §3.10.5 sends "<SEQ=SND.NXT><CTL=RST>" and has
  "all segments queued for transmission (except for the RST formed above)
  or retransmission ... flushed", the owed reply among them. Otherwise an
  <RST> is only this side's own reset, `<SEQ=SND.NXT><CTL=RST>` at `emptySeq`,
  where ABORT sends one (§3.10.5), and the connection is then deleted (`EventOk`); "A
  reset must not be sent if it is not clear that this is the case" (§3.5.2).
* SYN segments: every SYN carries ISS; an initial <SYN> only before the
  peer's SYN is processed; a <SYN,ACK> only in SYN-RECEIVED, with ACK =
  IRS+1 = RCV.NXT (§3.10.7.2, §3.10.7.3).
* Other non-<RST> segments only from SYN-RECEIVED on, with ACK set (§3.1,
  §3.10.7.3: "Any other control or data-bearing segment (not containing
  SYN) must have an ACK"), SEG.SEQ not past SND.NXT (§3.3.1: sequence space
  is sent in order) and at `emptySeq` when it takes none, and an ACK field that is RCV.NXT (`RcvNxtOk`).
* MSS only in SYN segments (MUST-65), value at most MMS_R - 20 (MUST-67).
* Window Scale only in a SYN; in a <SYN,ACK> only if the peer's initial
  <SYN> carried one; shift.cnt = R and R ≤ 14 (RFC 7323 §2.2, §2.3).
* Window field: in a SYN segment not scaled (RFC 7323 §2.2), so the offered
  window capped at the largest value the 16-bit field holds; otherwise
  RCV.WND >> Rcv.Wind.Shift (RFC 7323 §2.3), which must fit the field.
* Timestamps in a <SYN,ACK> only if the peer's initial <SYN> carried one, or
  the SYNs crossed and this side's initial <SYN> carried one (RFC 7323 §3.2).
* Once Snd.TS.OK, Timestamps in every non-<RST> segment, SYN segments
  included (RFC 7323 §3.2 "the TSopt MUST be sent in every non-<RST>
  segment for the duration of the connection").
* TSval: the clock's value at the time of sending (§3.2 "the current value of
  the timestamp clock"). An <RST> may instead carry zero (§5.2) when it is
  sent once the connection is over (`ended`), as the reset that closes it
  (`awaitingRstClose`), or while the connection does not use Timestamps
  (`tsOkNow` false: before both SYNs carried one, or never); inside a
  connection using Timestamps a reset's TSval is the timestamp clock as well
  (§5.4).
* TSecr with ACK set: TS.Recent as the log leaves it (§3.2 "MUST echo a
  recently received TSval", §4.3 rule 3); an <RST> may instead echo a TSval
  of the segment it answers (§5.2). The one case with no TSval to echo is a
  <SYN,ACK> with crossing SYNs where no handshake SYN of the peer carried
  one, which §3.2 still allows to carry TSopt; its TSecr is then not
  constrained. With ACK clear, TSecr is not constrained (it SHOULD be zero,
  §3.2).
* SACK-Permitted only in a SYN (RFC 2018 §2 "MUST NOT be sent on non-SYN
  segments"); SACK only if the peer's SYN segment carried SACK-Permitted
  (RFC 2018 §4), with blocks per `SackOptionOk`, over a queue that holds only
  octets that arrived.
* URG (§3.8.5): on non-reset segments, set when urgent data is outstanding, that is SND.UP
  is ahead of SEG.SEQ ("The absence of this flag indicates that there is no
  urgent data outstanding"); then SEG.SEQ + urgent = SND.UP (MUST-62), so
  the pointer is past at least one octet. When SND.UP is 65536 or more
  octets ahead, RFC 7323 Appendix A keeps the indicated point beyond the
  current segment's data so the receiver stays in urgent mode. Its suggested
  value 65535 is permitted; other values preserving that property are also
  permitted. The field is never left unconstrained on overflow.
* Data within the peer's window (`DataWindowOk`).
* No data octet past the highest right edge the peer offered, the one octet
  at SND.UNA apart (§3.8, §3.8.6; `OfferedEdgeOk`).
* ECN (RFC 3168 §6.1.1-§6.1.6): an ECN-setup <SYN,ACK> only after an
  ECN-setup SYN was received; ECT only on a segment with data (not a SYN
  segment, §6.1.1; not a pure ACK, §6.1.4) that retransmits no octet
  (§6.1.5) and is not a window probe (§6.1.6), and only when `ecnMayMark`;
  never CWR on a window probe (§6.1.6); once ECT has been set on a data
  packet, CWR "correctly set" (§6.1.1), that is on the first new data
  segment after a congestion window reduction (§6.1.2; on other segments it
  SHOULD NOT be set, which is allowed); on non-SYN, non-<RST> <ACK>s, ECE set
  only while ECN-Echo is on, and while it is on always when `ecnRequired`
  (§6.1.3). -/
def SendRules (net : Network) (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Tx) : Prop :=
  let s := x.seg
  let f := s.header.flags
  let loc := x.loc
  let st := sndState a p
  let probe := isProbe a p s
  SendSequenceOk a p s ∧
  (f.rst = true → f.fin = false ∧ f.urg = false ∧ f.psh = false) ∧
  (match owedReplies a p with
   | r :: rest => ReplyOk a p s r ∨
     (f.rst = true ∧
       (r :: rest).any (fun q => match q with
         | .rst orig => decide (RstFormOk orig s)
         | _ => false) = true) ∨
     (f.rst = true ∧ abortMayRst a p = true ∧ s.header.seq = emptySeq a p ∧ f.ack = false ∧ f.syn = false) ∨
     retryAckForm a p s (r :: rest) = true
   | [] =>
     f.rst = true →
       abortMayRst a p = true ∧ s.header.seq = emptySeq a p ∧ f.ack = false ∧ f.syn = false) ∧
  (f.syn = true → ∀ i, st.iss = some i → s.header.seq = i) ∧
  (f.syn = true → f.ack = false → phase a p = .start ∨ phase a p = .synSent) ∧
/- RFC 9293 §3.10.4 (SYN-RECEIVED STATE), verbatim:

   *  If no SENDs have been issued and there is no pending data to send,
      then form a FIN segment and send it, and enter FIN-WAIT-1 state;
      otherwise, queue for processing after entering ESTABLISHED state.
-/

/- RFC 9293 §3.10.8 (RETRANSMISSION TIMEOUT), verbatim:

   *  For any state if the retransmission timeout expires on a segment
      in the retransmission queue, send the segment at the front of the
      retransmission queue again, reinitialize the retransmission timer,
      and return.
-/

/- RFC 9293 §3.10.7.2 (LISTEN STATE, third check), verbatim:

        -  Set RCV.NXT to SEG.SEQ+1, IRS is set to SEG.SEQ, and any other
           control or text should be queued for processing later.  ISS
           should be selected and a SYN segment sent of the form:

              <SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>
-/

  /- A <SYN,ACK> acknowledges RCV.NXT: the peer's ISN + 1 until RCV.NXT moves,
     which before our SYN is acknowledged happens only in FIN-WAIT-1 entered
     by a CLOSE in SYN-RECEIVED (`receiveArrival`). -/

  (f.syn = true → f.ack = true →
      (peerSyn p).isSome = true ∧ (sndState a p).synAcked = false ∧
      RcvNxtOk a p s.header.ack) ∧
  (f.syn = false → f.rst = false →
      synced a p = true ∧ f.ack = true ∧ le32 s.header.seq st.nxt = true ∧
      (s.segLen = 0 → keepAliveForm st s = false → s.header.seq = emptySeq a p) ∧
      RcvNxtOk a p s.header.ack) ∧
  (∀ v ∈ s.mssValues, f.syn = true ∧ v + 20 ≤ cfg.mmsR) ∧
  (∀ c ∈ s.wsValues,
      f.syn = true ∧ (f.ack = true → peerInitialSynHas p (fun o => !o.wsValues.isEmpty) = true) ∧
      c = cfg.rcvShiftWanted ∧ cfg.rcvShiftWanted ≤ maxShift) ∧
  (if f.syn then s.header.window.toNat = min loc.rcvWnd 65535
   else s.header.window.toNat = loc.rcvWnd / 2 ^ rcvShiftNow a p ∧
        loc.rcvWnd / 2 ^ rcvShiftNow a p < 65536) ∧
  (s.isSynAck = true → s.tsValues ≠ [] →
      peerInitialSynHas p (fun o => !o.tsValues.isEmpty) = true ∨
      (crossingSyns p = true ∧
        (ourSyns p).any (fun o => o.isInitialSyn && !o.tsValues.isEmpty) = true)) ∧
  (tsOkNow a p = true → f.rst = false → s.tsValues ≠ []) ∧
  (∀ q ∈ s.tsValues,
      (q.1 = cfg.tsValue net s.header.srcPort s.header.dstPort x.t ∨
        (f.rst = true ∧ (ended p = true ∨ awaitingRstClose p = true ∨ tsOkNow a p = false) ∧
          q.1 = 0)) ∧
      (f.ack = true →
        (match tsState a p with
         | some c => q.2 = c.st.tsRecent
         | none => s.isSynAck = true ∧ crossingSyns p = true) ∨
        (f.rst = true ∧ q.2 ∈ lastRxTsVals p))) ∧
  (s.hasSackPermitted = true → f.syn = true) ∧
  (∀ bs ∈ s.sackValues,
      synced a p = true ∧ f.ack = true ∧ f.syn = false ∧ f.rst = false ∧
      (match peerSyn p with
       | some ps => ps.seg.hasSackPermitted = true
       | none => False) ∧
      SackOptionOk { held := loc.held, trigger := sackTrigger a p, priorHeld := sackPriorQueued a p } s.header.ack bs) ∧
  (∀ y, loc.held y = true → ∃ q, receiveState a p = some q ∧ y ∈ q.queued ∧ q.fin ≠ some y) ∧
  (f.rst = false → (f.urg = true ↔ ∃ up, loc.sndUp = some up ∧ lt32 s.header.seq up = true)) ∧
  (∀ up, loc.sndUp = some up → lt32 s.header.seq up = true →
      f.rst = false →
      if (up - s.header.seq).toNat < 65536 then s.header.urgent.toNat = (up - s.header.seq).toNat
      else s.data.length + (if f.syn then 1 else 0) < s.header.urgent.toNat) ∧
  DataWindowOk a p s ∧
  (s.isEcnSetupSynAck = true → (peerSyns p).any (·.isEcnSetupSyn) = true) ∧
  (x.ect = true →
      keepAliveForm st s = false ∧ f.syn = false ∧ s.data ≠ [] ∧
      (∀ i < s.data.length, sentBefore a p (s.firstDataSeq + UInt32.ofNat i) = false) ∧
      probe = false ∧ ecnMayMark p = true) ∧
  (f.cwr = true → probe = false) ∧
  (ectEver p = true → cwrPending a p = true → f.syn = false → newData a p s = true →
      probe = false → f.cwr = true) ∧
  (ectEver p = true → f.syn = false → cwrPending a p = false → f.cwr = false) ∧
  (f.syn = false → f.ack = true → f.rst = false →
      (f.ece = true → eceOn p = true) ∧
      (ecnRequired p = true → eceOn p = true → f.ece = true)) ∧
  OfferedEdgeOk a p s

/- RFC 9293 §3.4.1, verbatim:

  ISN = M + F(localip, localport, remoteip, remoteport, secretkey)

  where M is the 4 microsecond timer, and F() is a pseudorandom
  function (PRF) of the connection's identifying parameters ("localip,
  localport, remoteip, remoteport") and a secret key ("secretkey")
  (SHLD-1).  F() MUST NOT be computable from the outside (MUST-9), or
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

/-- A sent segment is correct after the log `p`: correctly encoded, within the
sending rules, and its data within the effective send MSS (MUST-16), with
MMS_S the IP layer's value (`mmsSFor`), so that the segment and its IP
options fit MMS_S (RFC 1122 §3.3.3: "A host that does not implement local
fragmentation MUST ensure that the transport layer (for TCP) ... obtains
MMS_S from the IP layer and does not send a datagram exceeding MMS_S in
size"). The exact
`ISN = M + F(...)` expression of RFC 9293 §3.4.1 is SHLD-1 (`IsnFormulaOk` in
`RecommendedTrace`), so TIME-WAIT reopen on fast connections (MAY-2 (1),
`ReopenIsnOk`) is not blocked by a SHOULD rule in the MUST layer while
MUST-8 (`IsnClockOk`) and MUST-9 (`IsnKeyedOk`) remain in `ValidTrace`. -/
def SendOk (net : Network) (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Tx) : Prop :=
  let pathCfg := cfg.pathVersion net.version
  Encodes net x.seg x.bytes ∧ SendRules net cfg a p x ∧ PathMtuSendOk pathCfg a p x ∧
  x.bytes.length + x.loc.ipOptionSize ≤ maxSegmentLen net ∧
  x.bytes.length + x.loc.ipOptionSize ≤ mmsSFor pathCfg p x ∧
  SegmentSizeOk (sendMssNow net.version a p) (mmsSFor pathCfg p x) x.loc.ipOptionSize x.seg


end TcpProtoSpec
