import Smollet.Spec.Rfc9293

/-!
# Where Fictionet differs from RFC 9293

Each `Departure` is one entry of `rfc/tcp/DEVIATIONS.md`, by its title: the
TCBs the entry allows after an event beside those smollet's specification
lists. One is added only for an entry of that file, allows no more than the
entry says, and has a run in `tests/suite/second_judge.rs` that is refused
without it. The relaxations of smollet's own list are departures of
smollet's, and none of them is enabled for a run.
-/

namespace Fictionet

open Smollet Smollet.Spec

/-- One thing that happens, and for a segment on the link its TSval, which
smollet's specification has no field for. Timestamps are compared as sequence
numbers are (RFC 7323 5.2). -/
structure Step extends Label where
  tsval : Option SeqNum := none

/-- What the program asked of its socket, in milliseconds: how long a
connection is idle before a keep-alive, and the user timeout. -/
structure Options where
  keepAlive : Option Nat := none
  timeout : Option Nat := none
  deriving Inhabited

/-- One way to read the record so far. -/
structure Reading where
  tcb : Tcb
  /-- Whether the peer's FIN was received; the TCB of a connection that has
  ended does not say. -/
  gotFin : Bool := false
  /-- Where the peer's FIN lies, once one came inside the window and before
  all the text ahead of it. -/
  finAt : Option SeqNum := none
  /-- Whether our SYN has a timestamp, and TS.Recent and Last.ACK.sent of RFC
  7323 4.3, the first with its time, for a peer whose SYN has one. Both SYNs having one, timestamps are
  agreed (3.2). -/
  saysTime : Bool := false
  tsRecent : Option (SeqNum × Instant) := none
  lastAck : SeqNum := ⟨0⟩
  /-- Whether a segment that R1 of RFC 7323 5.3 drops still waits for its
  ACK. -/
  owesAck : Bool := false
  /-- When a segment last drew an ACK that the host paces (`pacedAnswer`). -/
  drawnAt : Option Instant := none
  /-- When such an ACK last went. -/
  pacedAt : Option Instant := none
  options : Options := {}
  /-- Since when the peer has not answered: when the first segment went that
  waits for an ACK, or when SND.UNA last moved if some still wait. -/
  since : Option Instant := none
  /-- How often since then the host asked: it sent what starts at SND.UNA, or a
  keep-alive or window probe, one octet before it; and when it last did. -/
  asked : Nat := 0
  askedAt : Instant := ⟨0⟩
  /-- When the last acceptable segment came. -/
  heardAt : Instant := ⟨0⟩
  /-- The titles it took, and the place in the RFC for a connection it takes the
  host to have given up. -/
  used : List String := []
  /-- Whether it has every octet that came: it dropped none that another
  reading holds. -/
  hasAll : Bool := true
  /-- Whether a reading was dropped on the way here (`keep`) that could still
  go on. -/
  isPruned : Bool := false

/-- The FIN of `p`, if it lies in the window of `t` with text missing before
it. -/
def earlyFin (t : Tcb) (p : Packet) : Option SeqNum :=
  let tr := t.trim p.seg
  let isTaken := t.receives p && t.state.takesText && t.acceptable p.seg && !p.seg.syn &&
    !p.seg.rst && p.seg.ack.any (SeqNum.sle · t.sndNxt)
  if isTaken && tr.fin && tr.finSeq != t.rcvNxt then some tr.finSeq else none

/-- Whether `ms` milliseconds have passed since `t`, on a clock that counts
whole ones. -/
def hasPassed (ms : Nat) (t now : Instant) : Bool :=
  t.micros.toNat / 1000 + ms ≤ now.micros.toNat / 1000

/-- Whether nothing waits for an ACK or for the peer's window. -/
def isIdle (t : Tcb) : Bool :=
  t.sndUna == t.sndNxt && t.sendQueue.isEmpty

/-- How long TS.Recent is valid (RFC 7323 5.5): 24 days. -/
def stampLasts : Nat := 24 * 24 * 60 * 60 * 1000

/-- "R1) If there is a Timestamps option in the arriving segment, SEG.TSval <
TS.Recent, TS.Recent is valid (see later discussion), and if the RST bit is not
set" (RFC 7323 5.3), on a connection whose two SYNs had the option (3.2). -/
def Reading.isOld (r : Reading) (l : Step) : Bool :=
  match l.event, l.tsval, r.tsRecent with
  | .arrive p _, some ts, some (recent, at_) =>
    r.saysTime && r.tcb.receives p && !p.seg.rst && SeqNum.slt ts recent &&
      !hasPassed stampLasts at_ l.now
  | _, _, _ => false

/-- Whether `seg` occupies no sequence space, a SYN counted as none, as the
pace of 500 ms does. -/
def isEmpty (seg : Seg) : Bool :=
  seg.syn || seg.text.isEmpty && !seg.fin

/-- Whether the last paced ACK went less than 500 ms before `now`. -/
def Reading.isPaced (r : Reading) (now : Instant) : Bool :=
  r.pacedAt.any (!hasPassed 500 · now)

/-- Whether `p` draws an ACK that the host paces: it is empty and old, outside
the window, before a closed one, or its ACK is out of range, or it is a SYN, or
a reset in the window and not at RCV.NXT. -/
def Reading.drawsPaced (r : Reading) (l : Step) (p : Packet) : Bool :=
  let t := r.tcb
  let isOutOfRange := p.seg.ack.any fun ack =>
    !SeqNum.sle ack t.sndNxt || SeqNum.slt (ack.add t.maxSndWnd) t.sndUna
  t.receives p && t.synAcked && isEmpty p.seg &&
    if p.seg.rst then t.acceptable p.seg && p.seg.seq != t.rcvNxt
    else p.seg.syn || r.isOld l || !t.acceptable p.seg || t.rcvWnd == 0 || isOutOfRange

/-- `r` after the segment `p` came and left the TCB `t`. TS.Recent is as in RFC
7323 4.3: "(2) If: SEG.TSval >= TS.Recent and SEG.SEQ <= Last.ACK.sent then
SEG.TSval is copied to TS.Recent". -/
def Reading.took (r : Reading) (l : Step) (p : Packet) (t : Tcb) : Reading :=
  let isTaken := r.tcb.receives p && !p.seg.rst && r.tcb.acceptable p.seg && !r.isOld l
  let tsRecent := match l.tsval, r.tsRecent with
    | some ts, some (recent, _) =>
      if isTaken && SeqNum.sle recent ts && SeqNum.sle p.seg.seq r.lastAck then some (ts, l.now)
      else r.tsRecent
    | some ts, none => if p.seg.syn then some (ts, l.now) else none
    | none, _ => r.tsRecent
  let isMoved := t.sndUna != r.tcb.sndUna
  -- A peer with a closed window answers a probe without taking anything.
  let isAnswer := isMoved ||
    isTaken && (isIdle r.tcb || r.tcb.sndWnd == some 0 || t.sndWnd == some 0)
  { r with
    tsRecent
    finAt := (earlyFin r.tcb p).or r.finAt
    drawnAt := if r.drawsPaced l p && !r.isPaced l.now then some l.now else r.drawnAt
    heardAt := if isTaken || isMoved then l.now else r.heardAt
    since := if !isAnswer then r.since
      else if isMoved && t.sndUna != t.sndNxt then some l.now else none
    asked := if isAnswer then 0 else r.asked }

/-- `r` after the segment `p` went. The ACK that a segment draws goes in the same
run of the stack, so any ACK then may be it. -/
def Reading.sent (r : Reading) (l : Step) (p : Packet) : Reading :=
  let asks := p.seg.seq.add 1 == r.tcb.sndUna || p.seg.seq == r.tcb.sndUna && p.seg.len != 0
  let isAck := p.seg.ack.isSome && !p.seg.rst
  { r with
    lastAck := p.seg.ack.getD r.lastAck
    saysTime := if p.seg.syn then l.tsval.isSome else r.saysTime
    owesAck := r.owesAck && !isAck
    pacedAt := if isAck && r.drawnAt == some l.now then r.drawnAt else r.pacedAt
    since := if asks || p.seg.len != 0 then r.since.or (some l.now) else r.since
    asked := if asks then r.asked + 1 else r.asked
    askedAt := if asks then l.now else r.askedAt }

/-- `t`, one step after `r` on `l`, with what is known beside the TCB. -/
def Reading.to (r : Reading) (l : Step) (t : Tcb) : Reading :=
  let r := match l.event with
    | .arrive p _ => r.took l p t
    | .transmit p => r.sent l p
    | _ => r
  let r := { r with tcb := t }
  match t.state with
  | .closed => { r with owesAck := false }
  | .listen | .synSent =>
    { r with
      gotFin := false, finAt := none, tsRecent := none, drawnAt := none, pacedAt := none,
      owesAck := false }
  | s => { r with gotFin := s.finReceived }

/-- One entry of `rfc/tcp/DEVIATIONS.md`. -/
structure Departure where
  /-- The entry's title. -/
  title : String
  /-- What the entry allows beside the RFC. -/
  next : Reading → Step → List Reading
  /-- Whether what it allows stands in the place of what smollet's
  specification allows then. -/
  isInstead : Bool := false

/-- In CLOSING, LAST-ACK and TIME-WAIT a RECEIVE gives the octets received in
order and not yet read. -/
def leftWhileClosing : Departure where
  title := "RECEIVE gives the octets left while the connection closes"
  next r l := match l.event, r.tcb.state with
    | .receive (.ok data), .closing | .receive (.ok data), .lastAck
    | .receive (.ok data), .timeWait =>
      (r.tcb.receive [.unreadOutlastsClose] (.ok data)).map (r.to l)
    | _, _ => []

/-- In CLOSED, after the last octet, a RECEIVE says "connection closing" if
the peer's FIN was received. -/
def closedSaysHow : Departure where
  title := "RECEIVE in CLOSED says how the connection ended"
  next r l := match l.event with
    | .receive (.error .connectionClosing) =>
      if r.tcb.state == .closed && r.tcb.received.isEmpty && r.gotFin then [r] else []
    | _ => []

/-- An empty segment at RCV.NXT + RCV.WND is acceptable, always: it is read as
if the window were one octet wider. One with an old timestamp is dropped before
this (`oldTimestamp`). -/
def rightEdge : Departure where
  title := "An empty segment at the right window edge is acceptable"
  isInstead := true
  next r l := match l.event with
    | .arrive p _ =>
      let t := r.tcb
      if t.receives p && t.state != .synSent && p.seg.len == 0 && !p.seg.rst && t.rcvWnd != 0 &&
          !r.isOld l && p.seg.seq == t.rcvNxt.add t.rcvWnd then
        let r := { r with tcb := { t with rcvWnd := t.rcvWnd + 1 } }
        (next [] r.tcb l.toLabel).map fun t => r.to l { t with rcvWnd := t.rcvWnd - 1 }
      else []
    | _ => []

/-- A peer's MSS option below 48 is taken as 48. -/
def mssFloor : Departure where
  title := "Send MSS floor of 48"
  next r l := match l.event with
    | .arrive p iss => match p.seg.mss with
      | some m =>
        if p.seg.syn && m < 48 then
          let p := { p with seg := { p.seg with mss := some 48 } }
          (next [] r.tcb { l.toLabel with event := .arrive p iss }).map (r.to l)
        else []
      | none => []
    | _ => []

/-- An ACK for an unacceptable segment without text or FIN goes at most once
per 500 ms. Which of them gets none is seen only where the ACK is owed
(`oldTimestamp`). -/
def pacedAnswer : Departure where
  title := "Answers to unacceptable segments are paced per connection"
  next r l := match l.event with
    | .arrive p _ =>
      if r.isOld l && isEmpty p.seg && r.isPaced l.now then [r.to l r.tcb] else []
    | _ => []

/-- A keep-alive limit reached with no user timeout set resets the peer. -/
def keepAliveReset : Departure where
  title := "Keep-alive probe count, repeat interval, active reset, and user-timeout precedence"
  next r l := match l.event with
    | .timeout .user =>
      if isIdle r.tcb && r.options.timeout.isNone then
        (r.tcb.timeout [.resetOnAbandon] l.now .user).map (r.to l)
      else []
    | _ => []

/-- The entries that a run needs. -/
def departures : List Departure :=
  [leftWhileClosing, closedSaysHow, rightEdge, mssFloor, pacedAnswer, keepAliveReset]

/-! ## What the RFCs say and smollet's specification leaves out

Written as a `Departure` too, so that a run says when it needs one, but with
the place in the RFC for a title: they are no departures of Fictionet's. -/

/-- "Segments with higher beginning sequence numbers SHOULD be held for later
processing (SHLD-31)": the FIN of such a segment too. smollet's specification
holds the text alone, so there the peer has to send its FIN again. -/
def heldFin : Departure where
  title := "RFC 9293 3.10.7.4, seventh step: a FIN that came early is held"
  next r l := match l.event, r.finAt with
    | .arrive .., some fin =>
      (next [] r.tcb l.toLabel).flatMap fun t =>
        if t.state.takesText && t.rcvNxt == fin then
          (t.processFin l.now { off := 0, text := [], fin := true, finSeq := fin }).map
            (r.to l ·.tcb)
        else []
    | _, _ => []

/-- "then treat the arriving segment as not acceptable: Send an acknowledgment
in reply ... and drop the segment." smollet's specification has no timestamps.
The ACK is owed in the same run of the stack; one may answer several. -/
def oldTimestamp : Departure where
  title := "RFC 7323 5.3, R1: a segment with an old timestamp is dropped"
  isInstead := true
  next r l := if r.isOld l then [{ r.to l r.tcb with owesAck := true }] else []

/-- The places a run needs. -/
def leftOut : List Departure := [heldFin, oldTimestamp]

/-! ## Giving a connection up -/

/-- How many keep-alives without an answer end a connection. The socket has no
option for it; that for the time before a keep-alive says: "After nine questions
without an answer the connection ends." -/
def keepAliveLimit : Nat := 9

/-- What the RFC has a host give its connection up for at `now`, as far as the
record shows it. A user timeout counts from when the peer last answered. -/
def Reading.causes (r : Reading) (now : Instant) : List String :=
  let unanswered := fun ms => r.since.any (hasPassed ms · now)
  let isOpening := r.tcb.state == .synSent || r.tcb.state == .synReceived
  let isOut := fun ms =>
    if isIdle r.tcb then r.asked ≥ 2 && hasPassed ms r.heardAt now else unanswered ms
  -- "reaches a threshold R2 greater than R1"; "R2 SHOULD correspond to at least
  -- 100 seconds"; for a SYN "at least 3 minutes" (3.8.3).
  let isR2 := !isIdle r.tcb && r.asked > 3 && unanswered (if isOpening then 180000 else 100000)
  -- As `keepAliveReset` has it: the limit is reached, and since the last one its
  -- time passed and an RTO. The record does not show the RTO, only that it is
  -- 200 ms or more.
  let isDead := isIdle r.tcb && r.options.timeout.isNone && r.options.keepAlive.any fun ms =>
    r.asked ≥ keepAliveLimit && hasPassed (ms * (keepAliveLimit + 1)) r.heardAt now &&
      hasPassed (max ms 200) r.askedAt now
  [(r.options.timeout.any isOut, "RFC 9293 3.10.8: given up, the user timeout was over"),
   (isR2, "RFC 9293 3.8.3: given up, R2 was reached"),
   (isDead, "RFC 9293 3.8.4: given up, keep-alives had no answer")].filterMap
    fun (is, title) => if is then some title else none

end Fictionet
