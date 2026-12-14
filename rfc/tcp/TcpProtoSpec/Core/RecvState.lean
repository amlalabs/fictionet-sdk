import TcpProtoSpec.Core.SendState

namespace TcpProtoSpec

/-- Receive sequence state, including the actual retained out-of-order
positions (RFC 9293 §3.10.7.2–§3.10.7.4; RFC 7323 §5.3 R4–R5).
Positions already consumed never remain in the queue, including across
32-bit wrap. A queued segment is not subjected to PAWS a second time. -/
structure ReceiveState where
  next : UInt32
  queued : List UInt32
  fin : Option UInt32
  finDone : Bool
deriving DecidableEq, Repr

/-- Consume a contiguous prefix of received sequence positions, once each
(RFC 9293 §3.10.7.4 seventh and eighth steps). The finite queue bounds the
number of positions consumed. -/
def consumePositions : Nat → UInt32 → List UInt32 → UInt32
  | 0, n, _ => n
  | fuel + 1, n, qs =>
      if qs.contains n then consumePositions fuel (n + 1) qs else n

/- RFC 7323 §2.4, verbatim:

  1)  The receiver MUST honor, as in window, any segment that would
      have been in window for any <ACK> sent by the receiver.
-/

/- RFC 9293 §3.10.7.4, verbatim:

  o  Segments are processed in sequence.  Initial tests on
     arrival are used to discard old duplicates, but further
     processing is done in SEG.SEQ order.  If a segment's
     contents straddle the boundary between old and new, only the
     new parts are processed.
-/

/- RFC 9293 §3.10.7.3, verbatim:

      -  If SND.UNA > ISS (our SYN has been ACKed), change the
         connection state to ESTABLISHED, form an ACK segment

            <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>

      -  and send it.  Data or controls that were queued for
         transmission MAY be included.  Some TCP implementations
         suppress sending this segment when the received segment
         contains data that will anyways generate an acknowledgment in
         the later processing steps, saving this extra acknowledgment of
         the SYN from being sent.  If there are other controls or text
         in the segment, then continue processing at the sixth step
         under Section 3.10.7.4 where the URG bit is checked; otherwise,
         return.
-/

/-- Trim sequence positions to the current receive window or the still
unconsumed part of an earlier advertised window (RFC 9293 §3.10.7.4 first
step; RFC 7323 §2.4 rule 1). When `(peerSyn p).isNone` and we already sent a
SYN (SYN-SENT receiving a SYN,ACK with data/FIN, RFC 9293 §3.10.7.3), trim
positions past `SEG.SEQ + 1` to the unscaled window offered on our SYN
(RFC 7323 §2.2). -/
def receivePositions (a : Agreed) (p : List Event) (r : Rx) : List UInt32 :=
  ((List.range r.seg.segLen).map (fun i => r.seg.header.seq + UInt32.ofNat i)).filter
    fun y =>
      if (peerSyn p).isNone then
        y != r.seg.header.seq &&
          match (ourSyns p).getLast? with
          | some syn => inRange32 (r.seg.header.seq + 1) syn.header.window.toNat y
          | none => true
      else le32 r.d.rcvNxt y &&
        (inRange32 r.d.rcvNxt r.d.rcvWnd y ||
          (sentAcks a p).any (fun w => inRange32 w.1 w.2 y))

/- RFC 9293 §3.10.7.4, verbatim:

  Seventh, process the segment text:

  -  ESTABLISHED STATE

  -  FIN-WAIT-1 STATE

  -  FIN-WAIT-2 STATE

     o  Once in the ESTABLISHED state, it is possible to deliver
        segment data to user RECEIVE buffers.  Data from segments
        can be moved into buffers until either the buffer is full or
        the segment is empty.  If the segment empties and carries a
        PUSH flag, then the user is informed, when the buffer is
        returned, that a PUSH has been received.

     o  When the TCP endpoint takes responsibility for delivering
        the data to the user, it must also acknowledge the receipt
        of the data.

     o  Once the TCP endpoint takes responsibility for the data, it
        advances RCV.NXT over the data accepted, and adjusts RCV.WND
        as appropriate to the current buffer availability.  The
        total of RCV.NXT and RCV.WND should not be reduced.

     o  A TCP implementation MAY send an ACK segment acknowledging
        RCV.NXT when a valid segment arrives that is in the window
        but not at the left window edge (MAY-13).

     o  Please note the window management suggestions in
        Section 3.8.

     o  Send an acknowledgment of the form:

        <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>

     o  This acknowledgment should be piggybacked on a segment being
        transmitted if possible without incurring undue delay.

  -  CLOSE-WAIT STATE

  -  CLOSING STATE

  -  LAST-ACK STATE

  -  TIME-WAIT STATE

     o  This should not occur since a FIN has been received from the
        remote side.  Ignore the segment text.
-/

/- RFC 9293 §3.10.4, verbatim (CLOSE call, SYN-RECEIVED STATE):

  *  If no SENDs have been issued and there is no pending data to send,
     then form a FIN segment and send it, and enter FIN-WAIT-1 state;

RFC 9293 §3.10.7.4, verbatim (fifth check, FIN-WAIT-1 STATE):

  +  In addition to the processing for the ESTABLISHED state, if
     the FIN segment is now acknowledged, then enter FIN-WAIT-2
     and continue processing in that state.
-/

/- RFC 9293 §3.10.7.4, fifth check, ESTABLISHED: "If the ACK is a
duplicate (SEG.ACK =< SND.UNA), it can be ignored."
The seventh check processes the text in FIN-WAIT-1. The eighth check takes
the FIN and enters TIME-WAIT if our FIN has been acknowledged, or CLOSING
otherwise.
-/

/-- The receive state before optional out-of-order discarding. Data on a
passive SYN remains queued until the handshake completes; in-order data
and FIN advance RCV.NXT exactly (RFC 9293 §3.10.7.2–§3.10.7.4).
RCV.NXT moves once the connection is established after this arrival, or
when the arrival finds FIN-WAIT-1 entered by a CLOSE in SYN-RECEIVED (the
peer's SYN processed and our FIN sent, as `phase` reads it): there an ACK
of SEG.ACK = SND.UNA = ISS is a duplicate that is ignored, and the text and
FIN are processed (§3.10.4, §3.10.7.4 fifth, seventh and eighth checks).
After FIN, subsequent text cannot extend the stream (§3.10.7.4 seventh
step). An out-of-order FIN that the receiver discards leaves the previous
FIN and the eligible queued data in place. -/
def receiveArrival (a : Agreed) (p : List Event) (st : Option ReceiveState)
    (r : Rx) : Option ReceiveState :=
  if !r.taken then st
  else
    let old := st.getD { next := r.seg.header.seq + 1, queued := [], fin := none, finDone := false }
    if old.finDone then some old
    else
      let added := receivePositions a p r
      let finPosition := r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1)
      let offersFin := r.seg.header.flags.fin && added.contains finPosition
      let candidate :=
        if offersFin then
          match old.fin with
          | some f => some (if lt32 finPosition f then finPosition else f)
          | none => some finPosition
        else old.fin
      let eligible (fin : Option UInt32) (positions : List UInt32) :=
        (old.queued ++ positions).filter fun y =>
          le32 old.next y && (match fin with | none => true | some f => le32 y f)
      let qs := eligible candidate added
      let ready := established a (p ++ [.received r]) ||
        ((peerSyn p).isSome && (ourFinSeq p).isSome)
      let next := if ready then consumePositions qs.length old.next qs else old.next
      let finDone := candidate.any (fun f => lt32 f next)
      let discard := offersFin && (candidate != old.fin) && !finDone &&
        !r.d.queued.contains finPosition
      let queue := if discard then (eligible old.fin (added.filter (· != finPosition))).filter (le32 next)
        else qs.filter (le32 next)
      let fin := if discard then old.fin.filter (le32 next) else candidate
      some { next := next, queued := queue, fin := fin, finDone := finDone }

/-- One event updates receive state. Only the explicitly retained positions
survive an arrival; a send's SACK queue records any intervening discard
(RFC 2018 §8). `ReceiveQueueOk` and `SendRules` constrain these choices. -/
def receiveStep (a : Agreed) (st : Option ReceiveState) (pe : List Event × Event) :
    Option ReceiveState :=
  match pe.2 with
  | .received r => (receiveArrival a pe.1 st r).map fun q =>
      { q with queued := r.d.queued,
               fin := q.fin.filter (fun f => q.finDone || r.d.queued.contains f) }
  | .sent t => st.map fun q =>
      { q with queued := q.queued.filter (fun y => t.loc.held y || q.fin == some y) }
  | _ => st

/-- RCV.NXT and retained receive data obtained from the actual event prefix
(RFC 9293 §3.10.7.4; RFC 7323 §5.3). -/
def receiveState (a : Agreed) (p : List Event) : Option ReceiveState :=
  (withPrefix p).foldl (receiveStep a) none

/- RFC 9293 §3.10.7.4, verbatim:

  if the segment then begins at RCV.NXT.  Segments with higher
  beginning sequence numbers SHOULD be held for later
  processing (SHLD-31).
-/

/- RFC 2018 §8, verbatim:

  Note that the data receiver is permitted to discard data in its queue
  that has not been acknowledged to the data sender, even if the data
  has already been reported in a SACK option.  Such discarding of
  SACKed packets is discouraged, but may be used if the receiver runs
  out of buffer space.
-/

/-- Queue choices cannot invent bytes, retain consumed positions, or undo
the mandatory in-order advance (RFC 9293 §3.10.7.4; RFC 2018 §8). -/
def ReceiveQueueOk (a : Agreed) (p : List Event) (r : Rx) : Prop :=
  match receiveArrival a p (receiveState a p) r with
  | none => r.d.queued = []
  | some q => ∀ y ∈ r.d.queued, y ∈ q.queued

/-- The sequence number of the peer's FIN, once a segment carrying it was
taken. -/
def peerFinSeq (a : Agreed) (tr : List Event) : Option UInt32 :=
  (receiveState a tr).bind fun q => if q.finDone then q.fin else none

/-- A sent segment acknowledges the FIN at `fs`. -/
def acksFin (fs : UInt32) (t : Tx) : Bool :=
  t.seg.header.flags.ack && !t.seg.header.flags.rst && lt32 fs t.seg.header.ack

/-- The peer's FIN was taken and acknowledged ("advance RCV.NXT over the FIN,
and send an acknowledgment for the FIN", §3.10.7.4 eighth check). -/
def peerFinDone (a : Agreed) (tr : List Event) : Bool :=
  match peerFinSeq a tr with
  | some fs => (txs tr).any (acksFin fs)
  | none => false

/-- This side's FIN is acknowledged (SND.UNA past it). -/
def ourFinAcked (a : Agreed) (tr : List Event) : Bool :=
  match ourFinSeq tr with
  | some fs => lt32 fs (sndState a tr).una
  | none => false

/- RFC 9293 §3.10.4, verbatim:

   ESTABLISHED STATE

   *  Queue this until all preceding SENDs have been segmentized, then
      form a FIN segment and send it.  In any case, enter FIN-WAIT-1
      state.
-/

/-- This side closed first: it called CLOSE (`.closeRequested`) or sent FIN
before consuming the peer's FIN (RFC 9293 §3.10.4: "In any case, enter
FIN-WAIT-1 state"; §3.10.7.4 eighth step: peer FIN in FIN-WAIT-1 enters
CLOSING or TIME-WAIT). -/
def activeClose (a : Agreed) (tr : List Event) : Bool :=
  match (withPrefix tr).find? (fun pe =>
      match pe.2 with
      | .closeRequested _ => true
      | .sent t => t.seg.header.flags.fin && !t.seg.header.flags.rst
      | _ => false) with
  | some pe => (peerFinSeq a pe.1).isNone
  | none => false

/-- FIN-WAIT-2 starts when the peer acknowledges this side's active close
and we are still waiting for the peer's FIN (§3.10.7.4 fifth check). -/
def finWait2 (a : Agreed) (tr : List Event) : Bool :=
  activeClose a tr && ourFinAcked a tr && (peerFinSeq a tr).isNone

/- RFC 9293 §3.3.2, verbatim:

  TIME-WAIT -  represents waiting for enough time to pass to be sure
     the remote TCP peer received the acknowledgment of its connection
     termination request and to avoid new connections being impacted by
     delayed segments from previous connections.
-/

/-- TIME-WAIT: closed first, this side's FIN acknowledged, the peer's FIN
taken (§3.10.7.4 fifth and eighth checks). -/
def timeWait (a : Agreed) (tr : List Event) : Bool :=
  activeClose a tr && ourFinAcked a tr && (peerFinSeq a tr).isSome

/- RFC 9293 §3.3.2, verbatim:

  CLOSING -  represents waiting for a connection termination request
     acknowledgment from the remote TCP peer.
-/

/-- CLOSING: closed first, the peer's FIN taken, this side's FIN not yet
acknowledged. -/
def closing (a : Agreed) (tr : List Event) : Bool :=
  activeClose a tr && (peerFinSeq a tr).isSome && !ourFinAcked a tr

/- RFC 9293 §3.3.2, verbatim:

  LAST-ACK -  represents waiting for an acknowledgment of the
     connection termination request previously sent to the remote TCP
     peer (this termination request sent to the remote TCP peer already
     included an acknowledgment of the termination request sent from
     the remote TCP peer).
-/

/-- LAST-ACK: the peer's FIN taken first, then this side's FIN sent. -/
def lastAck (a : Agreed) (tr : List Event) : Bool :=
  !activeClose a tr && (ourFinSeq tr).isSome && (peerFinSeq a tr).isSome

/- RFC 9293 §3.10.7.4, verbatim:

     +  The only thing that can arrive in this state is an
        acknowledgment of our FIN.  If our FIN is now
        acknowledged, delete the TCB, enter the CLOSED state, and
        return.

  o  TIME-WAIT STATE

     +  The only thing that can arrive in this state is a
        retransmission of the remote FIN.  Acknowledge it, and
        restart the 2 MSL timeout.
-/

/-- A segment arriving in TIME-WAIT, after the log `p`, restarts the 2 MSL
timer (§3.10.7.4).

* Eighth check: a FIN that is processed, "Remain in the TIME-WAIT state.
  Restart the 2 MSL time-wait timeout."
* Fifth check: "The only thing that can arrive in this state is a
  retransmission of the remote FIN. Acknowledge it, and restart the 2 MSL
  timeout." The retransmission carries the FIN already taken, at the same
  sequence number, so it lies before RCV.NXT and the first check answers it
  with an ACK (`RxAction.replyAck`); that ACK is the acknowledgment, and
  the timer restarts. A segment PAWS rejects (RFC 7323 §5.3 R1) is an old
  duplicate, not the peer's retransmission, and a SYN is answered by the
  fourth check. -/
def restartsTimeWait (a : Agreed) (p : List Event) (r : Rx) : Bool :=
  r.seg.header.flags.fin && !r.seg.header.flags.rst &&
  (r.d.action == .process ||
    (r.d.action == .replyAck && !r.seg.header.flags.syn && r.d.verdict != .rejectSendAck &&
      peerFinSeq a p == some (finSeqOf r.seg)))

/- RFC 9293 §3.6.1, verbatim:

  When a connection is closed actively, it MUST linger in the TIME-WAIT
  state for a time 2xMSL (Maximum Segment Lifetime) (MUST-13).
-/

/-- When the time-wait timer was last started: on entering TIME-WAIT, and
again on each arriving FIN, the retransmission of the peer's FIN included
(`restartsTimeWait`). -/
def twAnchor (a : Agreed) (tr : List Event) : Nat :=
  (withPrefix tr).foldl (fun acc pe =>
    if timeWait a (pe.1 ++ [pe.2]) then
      if !timeWait a pe.1 then pe.2.time
      else
        match pe.2 with
        | .received r => if restartsTimeWait a pe.1 r then r.t else acc
        | _ => acc
    else acc) 0

/-- An outstanding byte and its transmission history. Removing acknowledged
positions distinguishes later sequence cycles (RFC 9293 §3.4;
RFC 7323 §2.4 rules 3–5). -/
structure SentOctet where
  seq : UInt32
  value : UInt8
  count : Nat
  originalInWindow : Bool
  /-- End of the segment retaining this byte. A partial ACK does not
  require repackaging the retransmission queue (RFC 9293 §3.8). -/
  keepUntil : UInt32

/- RFC 2018 §8, verbatim:

  Since the data receiver may later discard data reported in a SACK
  option, the sender MUST NOT discard data before it is acknowledged by
  the Acknowledgment Number field in the TCP header.
-/

/-- Outstanding data, updated from sends and advancing ACKs. The original
window test covers the whole segment (RFC 7323 §2.4 rule 4). -/
def sentOctets (a : Agreed) (tr : List Event) : List SentOctet :=
  (withPrefix tr).foldl (fun held pe =>
    match pe.2 with
    | .sent t =>
      if t.seg.header.flags.rst || keepAliveForm (sndState a pe.1) t.seg then held else
      let inside := match peerAckWindow a pe.1 with
        | none => false
        | some (ak, w) => (List.range t.seg.data.length).all
            (fun i => inRange32 ak w (t.seg.firstDataSeq + UInt32.ofNat i))
      (List.range t.seg.data.length).foldl (fun hs i =>
        let y := t.seg.firstDataSeq + UInt32.ofNat i
        let e := t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length
        if hs.any (fun h => h.seq == y) then
          hs.map (fun h => if h.seq == y then
            { h with count := h.count + 1, keepUntil := if lt32 h.keepUntil e then e else h.keepUntil }
            else h)
        else hs ++ [{ seq := y, value := t.seg.data.getD i 0,
                      count := 1, originalInWindow := inside, keepUntil := e }]) held
    | .received _ =>
      let before := sndState a pe.1
      let after := sndState a (pe.1 ++ [pe.2])
      if lt32 before.una after.una then
        held.filter (fun h => !le32 h.keepUntil after.una)
      else held
    | _ => held) []

/-- An outstanding occurrence, excluding earlier sequence cycles
(RFC 7323 §2.4). -/
def sentBefore (a : Agreed) (tr : List Event) (y : UInt32) : Bool :=
  (sentOctets a tr).any (fun h => h.seq == y)

/-- Transmission count for the outstanding occurrence (RFC 7323 §2.4). -/
def sendCount (a : Agreed) (tr : List Event) (y : UInt32) : Nat :=
  ((sentOctets a tr).find? (fun h => h.seq == y)).map (·.count) |>.getD 0

/- RFC 7323 §2.4, verbatim:

  4)  On first retransmission, or if the sequence number is out of
      window by less than 2^Rcv.Wind.Shift, then do normal
      retransmission(s) without regard to the receiver window as long
      as the original segment was in window when it was sent.
-/

/-- The original segment was wholly in window (RFC 7323 §2.4 rule 4). -/
def OrigInWindow (a : Agreed) (tr : List Event) (y : UInt32) : Prop :=
  ∃ h ∈ sentOctets a tr, h.seq = y ∧ h.originalInWindow = true

/- RFC 7323 §2.4, verbatim:

  3)  The initial transmission MUST be within the window announced by
      the most recent <ACK>.
-/

/- RFC 3168 §6.1.5, verbatim:

  This document specifies ECN-capable TCP implementations MUST NOT set
  either ECT codepoint (ECT(0) or ECT(1)) in the IP header for
  retransmitted data packets, and that the TCP data receiver SHOULD
  ignore the ECN field on arriving data packets that are outside of the
  receiver's current window.  This is for greater security against
  denial-of-service attacks, as well as for robustness of the ECN
  congestion indication with packets that are dropped later in the
  network.

  First, we note that if the TCP sender were to set an ECT codepoint on
  a retransmitted packet, then if an unnecessarily-retransmitted packet
  was later dropped in the network, the end nodes would never receive
  the indication of congestion from the router setting the CE
  codepoint.  Thus, setting an ECT codepoint on retransmitted data
  packets is not consistent with the robust delivery of the congestion
  indication even for packets that are later dropped in the network.

  In addition, an attacker capable of spoofing the IP source address of
  the TCP sender could send data packets with arbitrary sequence
  numbers, with the CE codepoint set in the IP header.  On receiving
  this spoofed data packet, the TCP data receiver would determine that
  the data does not lie in the current receive window, and return a
  duplicate acknowledgement.  We define an out-of-window packet at the
  TCP data receiver as a data packet that lies outside the receiver's
  current window.  On receiving an out-of-window packet, the TCP data
  receiver has to decide whether or not to treat the CE codepoint in
  the packet header as a valid indication of congestion, and therefore
  whether to return ECN-Echo indications to the TCP data sender.  If
  the TCP data receiver ignored the CE codepoint in an out-of-window
  packet, then the TCP data sender would not receive this possibly-
  legitimate indication of congestion from the network, resulting in a
  violation of end-to-end congestion control.  On the other hand, if
  the TCP data receiver honors the CE indication in the out-of-window
  packet, and reports the indication of congestion to the TCP data
  sender, then the malicious node that created the spoofed, out-of-
  window packet has successfully "attacked" the TCP connection by
  forcing the data sender to unnecessarily reduce (halve) its
  congestion window.  To prevent such a denial-of-service attack, we
  specify that a legitimate TCP data sender MUST NOT set an ECT
  codepoint on retransmitted data packets, and that the TCP data
  receiver SHOULD ignore the CE codepoint on out-of-window packets.

  One drawback of not setting ECT(0) or ECT(1) on retransmitted packets
  is that it denies ECN protection for retransmitted packets.  However,
-/

/-- An initial transmission in the current sequence cycle
(RFC 7323 §2.4 rule 3; RFC 3168 §6.1.2). -/
def newData (a : Agreed) (tr : List Event) (s : Segment) : Bool :=
  !s.header.flags.rst && !keepAliveForm (sndState a tr) s &&
  (List.range s.data.length).any fun i => !sentBefore a tr (s.firstDataSeq + UInt32.ofNat i)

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

/- RFC 3168 §6.1.6, verbatim:

  When the TCP data receiver advertises a zero window, the TCP data
  sender sends window probes to determine if the receiver's window has
  increased.  Window probe packets do not contain any user data except
  for the sequence number, which is a byte.  If a window probe packet
  is dropped in the network, this loss is not detected by the receiver.
  Therefore, the TCP data sender MUST NOT set either an ECT codepoint
  or the CWR bit on window probe packets.
-/

/-- The engine's effective send window: SND.UNA and the distance to the
last adopted right edge (`SndState.effWnd`), zero once SND.UNA reaches or
passes that edge. A window update sets the width to SND.WND, so before our
SYN is acknowledged the peer's unscaled SYN window starts at SND.UNA; an ACK
that moves SND.UNA without an update takes the octets acknowledged off the
width, saturating at 0. The width is kept step by step, not recomputed as
SND.WL2 + SND.WND - SND.UNA in sequence space: stale ACKs can move SND.UNA
any distance past the retained edge, and past half the sequence space the
modular comparison would call that edge ahead again. None before a window
has been adopted. The literal window remains `peerAckWindow`, and the
historical bound `maxOfferedEdge`. -/
def effectiveWindow (a : Agreed) (tr : List Event) : Option (UInt32 × Nat) :=
  let st := sndState a tr
  st.wnd.map fun _ => (st.una, st.effWnd)

/-- A window probe (RFC 9293 §3.8.6.1, RFC 3168 §6.1.6): data sent while the
send window is zero. The window is the effective one (`effectiveWindow`),
the window the sender may use: an ACK that advances SND.UNA without a
window update closes it as the ACKed octets come off it, while the literal
SND.WND (`peerAckWindow`) is unchanged. §3.8.6.1 probes a zero send
window, which the sender cannot use for new data; §6.1.6 keeps ECT and CWR
off those probes. -/
def isProbe (a : Agreed) (tr : List Event) (s : Segment) : Bool :=
  !s.data.isEmpty &&
  match effectiveWindow a tr with
  | some (_, w) => w == 0
  | none => false

/- RFC 9293 §3.1, verbatim:

  Acknowledgment Number:  32 bits

    If the ACK control bit is set, this field contains the value of the
    next sequence number the sender of the segment is expecting to
    receive.  Once a connection is established, this is always sent.
-/

/-- The ACK field and receive decisions carry the actual next expected
sequence position, not an arbitrary covered prefix (RFC 9293 §3.1,
§3.10.7.4; RFC 7323 §4.3, §5.3). -/
def RcvNxtOk (a : Agreed) (tr : List Event) (n : UInt32) : Prop :=
  match receiveState a tr with
  | none => True
  | some q => n = q.next

/-- The segment that triggered the next ACK, for the SACK and D-SACK rules:
the newest segment received when the receiver took it (recording both the
accepted data span, in the window and before a FIN kept before the arrival,
for a segment that does not reach RCV.NXT up to its first octet the arrival
did not retain, and the untrimmed raw span), or an out-of-window
non-RST non-SYN data segment answered with `.replyAck` or processed on a
zero window (for RFC 2883 §4 below-cumulative-ACK D-SACK blocks), along with
pre-arrival `RCV.NXT` and whether an ACK was already sent after that arrival. -/
def sackTrigger (a : Agreed) (tr : List Event) : Option AckTrigger :=
  match (withPrefix tr).filterMap (fun pe => pe.2.rx?.map (pe.1, ·)) |>.getLast? with
  | some (p, r) =>
    let acked := (tr.drop (p.length + 1)).any fun e => match e with
      | .sent t => t.seg.header.flags.ack && !t.seg.header.flags.rst
      | _ => false
    if r.taken then
      let keptFin := (receiveState a p).bind (·.fin)
      let advanced := inRange32 r.seg.firstDataSeq r.seg.data.length r.d.rcvNxt
      let qs := ((receivePositions a p r).filter
        (fun y => inRange32 r.seg.firstDataSeq r.seg.data.length y &&
          match keptFin with
          | some f => lt32 y f
          | none => true)).takeWhile
        (fun y => advanced || r.d.queued.contains y)
      some { firstSeq := qs.headD r.seg.firstDataSeq, len := qs.length,
             advancedAck := advanced,
             rawFirstSeq := r.seg.firstDataSeq, rawLen := r.seg.data.length, taken := true,
             priorRcvNxt := r.d.rcvNxt, alreadyAcked := acked }
    else if r.d.verdict == .outsideWindow &&
        (r.d.action == .replyAck || r.d.action == .process) &&
        !r.seg.header.flags.rst && !r.seg.header.flags.syn && 0 < r.seg.data.length then
      some { firstSeq := r.seg.firstDataSeq, len := 0, advancedAck := true,
             rawFirstSeq := r.seg.firstDataSeq, rawLen := r.seg.data.length, taken := false,
             priorRcvNxt := r.d.rcvNxt, alreadyAcked := acked }
    else none
  | none => none

/-- Whether octet `y` was already queued above RCV.NXT before the most recent
received segment arrived (used by `DsackBlockOk` to verify that above-ACK
D-SACK blocks report genuinely duplicate data, RFC 2883 §4). -/
def sackPriorQueued (a : Agreed) (tr : List Event) (y : UInt32) : Bool :=
  match (withPrefix tr).filterMap (fun pe => pe.2.rx?.map (pe.1, ·)) |>.getLast? with
  | some (p, _) =>
    match receiveState a p with
    | some q => decide (y ∈ q.queued) && decide (q.fin ≠ some y)
    | none => false
  | none => false

/-- The TSvals of the last segment received (for an <RST> sent in reply,
RFC 7323 §5.2). -/
def lastRxTsVals (tr : List Event) : List UInt32 :=
  match (rxs tr).getLast? with
  | some r => r.seg.tsValues.map (·.1)
  | none => []


end TcpProtoSpec
