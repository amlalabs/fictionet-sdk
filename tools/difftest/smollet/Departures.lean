import Smollet.Spec.Rfc9293

/-!
# Where Fictionet differs from RFC 9293

Each `Departure` is one entry of `rfc/tcp/DEVIATIONS.md`, by its title: the
TCBs the entry allows after an event beside those smollet's specification
lists, or the ACK it lets the host leave out. One is added only for an entry of that file, allows no more than the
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
  /-- The first segment of this run of the stack that waits for its ACK, and
  the rule it rests on (`Reading.draws`). -/
  owed : Option String := none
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

/-- Whether `seg` occupies no sequence space, as the pace of 500 ms counts it: a
SYN as none, but for one in TIME-WAIT. -/
def isEmpty (t : Tcb) (seg : Seg) : Bool :=
  if seg.syn then t.state != .timeWait else seg.text.isEmpty && !seg.fin

/-- Whether the last paced ACK went less than 500 ms before `now`. -/
def Reading.isPaced (r : Reading) (now : Instant) : Bool :=
  r.pacedAt.any (!hasPassed 500 · now)

/-- Whether `seg` acknowledges something not yet sent. -/
def isUnsent (t : Tcb) (seg : Seg) : Bool :=
  seg.ack.any (SeqNum.slt t.sndNxt ·)

/-- Whether the ACK of `seg` lies below SND.UNA - MAX.SND.WND. -/
def isTooOld (t : Tcb) (seg : Seg) : Bool :=
  seg.ack.any fun ack => SeqNum.slt (ack.add t.maxSndWnd) t.sndUna

/-- Whether `p` draws an ACK that the host paces: it is empty and old, outside
the window, before a closed one, or its ACK is out of range, or it is a SYN, or
a reset in the window and not at RCV.NXT. -/
def Reading.drawsPaced (r : Reading) (l : Step) (p : Packet) : Bool :=
  let t := r.tcb
  t.receives p && t.synAcked && isEmpty t p.seg &&
    if p.seg.rst then t.acceptable p.seg && p.seg.seq != t.rcvNxt
    else p.seg.syn || r.isOld l || !t.acceptable p.seg || t.rcvWnd == 0 ||
      isUnsent t p.seg || isTooOld t p.seg

/-- What `p` is if it draws an ACK at once, and the rule. Smollet's specification
allows the ACK and does not ask for it. A segment that is answered with a reset
is not here, so in SYN-RECEIVED only one that is not acceptable is. -/
def Reading.draws (r : Reading) (l : Step) (p : Packet) : Option String :=
  let t := r.tcb
  if !t.receives p || p.seg.rst || [.closed, .listen, .synSent].contains t.state then none
  else if r.isOld l then some "a segment with an old timestamp (RFC 7323 5.3, R1)"
  else if p.seg.syn && t.state != .synReceived then some "a SYN (RFC 5961 4.2, a MUST)"
  else if !t.acceptable p.seg then
    some "a segment that is not acceptable (RFC 9293 3.10.7.4, first step, a small \"should\")"
  else if t.state == .synReceived then none
  else if isUnsent t p.seg then some "an ACK of something not yet sent (RFC 5961 5.2, a MUST)"
  else if isTooOld t p.seg then some "an ACK that is too old (RFC 5961 5.2, a MUST)"
  else none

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
    owed := r.owed.or (r.draws l p)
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
    owed := if isAck then none else r.owed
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
  | .closed => { r with owed := none }
  | .listen | .synSent =>
    { r with
      gotFin := false, finAt := none, tsRecent := none, drawnAt := none, pacedAt := none,
      owed := none }
  | s => { r with gotFin := s.finReceived }

/-- One entry of `rfc/tcp/DEVIATIONS.md`. -/
structure Departure where
  /-- The entry's title. -/
  title : String
  /-- What the entry allows beside the RFC. -/
  next : Reading → Step → List Reading := fun _ _ => []
  /-- Whether what it allows stands in the place of what smollet's
  specification allows then. -/
  isInstead : Bool := false
  /-- Whether the ACK that a segment draws may stay away. -/
  excuses : Reading → Step → Bool := fun _ _ => false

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

/-- Whether `l` is a SYN in the window, whose ACK is a challenge ACK. -/
def Reading.isChallenge (r : Reading) (l : Step) : Bool :=
  match l.event with
  | .arrive p _ => p.seg.syn && r.tcb.acceptable p.seg && !r.isOld l
  | _ => false

/-- An ACK for an unacceptable segment without text or FIN goes at most once
per 500 ms. -/
def pacedAnswer : Departure where
  title := "Answers to unacceptable segments are paced per connection"
  excuses r l := match l.event with
    | .arrive p _ => isEmpty r.tcb p.seg && r.isPaced l.now && !r.isChallenge l
    | _ => false

/-- The ACK for a SYN in the window goes at most once in the same 500 ms. -/
def pacedChallenge : Departure where
  title := "Challenge ACKs share the per-connection 500 ms pace"
  excuses r l := r.isChallenge l && r.tcb.state != .timeWait && r.isPaced l.now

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
  [leftWhileClosing, closedSaysHow, rightEdge, mssFloor, pacedAnswer, pacedChallenge,
    keepAliveReset]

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
in reply ... and drop the segment." smollet's specification has no
timestamps. -/
def oldTimestamp : Departure where
  title := "RFC 7323 5.3, R1: a segment with an old timestamp is dropped"
  isInstead := true
  next r l := if r.isOld l then [r.to l r.tcb] else []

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
