import Departures

/-!
# Reading one run

Reads the record of one TCP socket from standard input and says whether
smollet's specification, with the entries of `Departures.lean`, allows it.
`src/second_judge.rs` writes the record, one line for each thing that
happened:

    passive PORT                    an OPEN that listens
    active ADDR PORT ADDR PORT      an OPEN from an address to an address
    send HEX, receive HEX           the octets a call took or gave
    options MS MS                   the keep-alive time and the user timeout
    finished, invalid               a RECEIVE with no octets left, or refused
    close, abort
    poll MICROSECONDS               the stack runs: the segments it took from
    in ..., out ...                 the link, those it sent, each in order,
    state STATE                     and the state it says it is in then, or
                                    `-` where it was not asked

Inside one run of the stack the order of a segment taken and one sent is
not seen, so every order is tried.
-/

namespace Fictionet

open Smollet Smollet.Spec

/-! ## The record -/

/-- A segment on the link. -/
structure Segment where
  packet : Packet
  tsval : Option SeqNum

def Segment.arrives (s : Segment) (now : Instant) (iss : SeqNum) : Step :=
  { now, event := .arrive s.packet iss, tsval := s.tsval }

def Segment.goes (s : Segment) (now : Instant) : Step :=
  { now, event := .transmit s.packet, tsval := s.tsval }

/-- One line, or one run of the stack. -/
inductive Entry where
  | options (o : Options)
  | call (e : Event)
  | state (s : Option State)
  | poll (now : Instant) (taken sent : List Segment) (after : Option State)

/-- What one line says. -/
inductive Line where
  | options (o : Options)
  | call (e : Event)
  | poll (now : Instant)
  | taken (s : Segment)
  | sent (s : Segment)
  | state (s : Option State)

def number (w : String) : Except String Nat :=
  w.toNat?.elim (.error s!"not a number: {w}") .ok

/-- `-` for an option or an ACK that is not there. -/
def numberIf (w : String) : Except String (Option Nat) :=
  if w == "-" then .ok none else some <$> number w

def digit (c : Char) : UInt8 :=
  if c ≤ '9' then (c.toNat - '0'.toNat).toUInt8 else (c.toNat - 'a'.toNat + 10).toUInt8

def octets (w : String) : List UInt8 :=
  let rec go : List Char → List UInt8 → List UInt8
    | a :: b :: rest, out => go rest ((digit a * 16 + digit b) :: out)
    | _, out => out.reverse
  if w == "-" then [] else go w.toList []

def endpoint (addr port : String) : Except String Endpoint := do
  let port := (← number port).toUInt16
  if let some a := Std.Net.IPv4Addr.ofString addr then return { addr := .v4 a, port }
  if let some a := Std.Net.IPv6Addr.ofString addr then return { addr := .v6 a, port }
  throw s!"not an address: {addr}"

def seqNum (n : Nat) : SeqNum := ⟨n.toUInt32⟩

def segment : List String → Except String Segment
  | [sa, sp, da, dp, seq, ack, flags, wnd, mss, scale, tsval, text] => do
    let has := fun (c : Char) => flags.toList.contains c
    return {
      packet := {
        src := ← endpoint sa sp, dst := ← endpoint da dp,
        seg := {
          seq := seqNum (← number seq), ack := (← numberIf ack).map seqNum,
          syn := has 'S', fin := has 'F', rst := has 'R', wnd := (← number wnd).toUInt16,
          mss := (← numberIf mss).map (·.toUInt16), wscale := (← numberIf scale).map (·.toUInt8),
          text := octets text } },
      tsval := (← numberIf tsval).map seqNum }
  | ws => throw s!"not a segment: {ws}"

/-- `-` for a state that was not asked. -/
def state : String → Except String (Option State)
  | "-" => .ok none
  | "Closed" => .ok (some .closed)
  | "Listen" => .ok (some .listen)
  | "SynSent" => .ok (some .synSent)
  | "SynReceived" => .ok (some .synReceived)
  | "Established" => .ok (some .established)
  | "FinWait1" => .ok (some .finWait1)
  | "FinWait2" => .ok (some .finWait2)
  | "CloseWait" => .ok (some .closeWait)
  | "Closing" => .ok (some .closing)
  | "LastAck" => .ok (some .lastAck)
  | "TimeWait" => .ok (some .timeWait)
  | w => .error s!"not a state: {w}"

/-- One line. The ISS of an active OPEN is put in later (`withIss`). -/
def line (l : String) : Except String Line := do
  match (l.splitOn " ").filter (· != "") with
  | ["passive", port] =>
    return .call (.openPassive { addr := none, port := (← number port).toUInt16 } (.ok ()))
  | ["active", la, lp, ra, rp] =>
    return .call (.openActive (← endpoint la lp) (some (← endpoint ra rp)) ⟨0⟩ (.ok ()))
  | ["send", w] => return .call (.send (octets w) (.ok ()))
  | ["receive", w] => return .call (.receive (.ok (octets w)))
  | ["options", k, t] =>
    return .options { keepAlive := ← numberIf k, timeout := ← numberIf t }
  | ["finished"] => return .call (.receive (.error .connectionClosing))
  | ["invalid"] => return .call (.receive (.error .connectionDoesNotExist))
  | ["close"] => return .call (.close (.ok ()))
  | ["abort"] => return .call (.abort (.ok ()))
  | ["poll", us] => return .poll ⟨(← number us).toUInt64⟩
  | "in" :: ws => return .taken (← segment ws)
  | "out" :: ws => return .sent (← segment ws)
  | ["state", s] => return .state (← state s)
  | _ => throw s!"not a line of a record: {l}"

/-- The lines as entries, each with the number of its first line. -/
def entries (ls : List Line) : Except String (List (Nat × Entry)) := do
  let mut out := []
  let mut run : Option (Nat × Instant × List Segment × List Segment) := none
  let mut at_ := 0
  for l in ls do
    at_ := at_ + 1
    match l, run with
    | .poll now, none => run := some (at_, now, [], [])
    | .taken p, some (n, now, i, o) => run := some (n, now, p :: i, o)
    | .sent p, some (n, now, i, o) => run := some (n, now, i, p :: o)
    | .state s, some (n, now, i, o) =>
      out := (n, .poll now i.reverse o.reverse s) :: out
      run := none
    | .state s, none => out := (at_, .state s) :: out
    | .call e, none => out := (at_, .call e) :: out
    | .options o, none => out := (at_, .options o) :: out
    | _, _ => throw s!"line {at_} is out of place"
  return out.reverse

/-- The ISS of a connection is that of the first SYN sent after it is
opened, or 0 when none goes. -/
def isses (es : List (Nat × Entry)) : List (SeqNum × Nat × Entry) :=
  es.foldr (init := []) fun (n, e) rest =>
    let later := match rest with
      | (iss, _) :: _ => iss
      | [] => ⟨0⟩
    let iss := match e with
      | .poll _ _ sent _ => ((sent.find? (·.packet.seg.syn)).map (·.packet.seg.seq)).getD later
      | _ => later
    (iss, n, e) :: rest

/-! ## Following it -/

/-- Adds `r`, or keeps the reading of the same TCB that used less. The
short comparisons come first because that of the whole TCB is slow. -/
def add (rs : List Reading) (r : Reading) : List Reading :=
  match rs with
  | [] => [r]
  | s :: rest =>
    if s.finAt == r.finAt && s.tsRecent == r.tsRecent && s.saysTime == r.saysTime &&
        s.lastAck == r.lastAck && s.owed == r.owed && s.drawnAt == r.drawnAt &&
        s.pacedAt == r.pacedAt && s.since == r.since && s.asked == r.asked && s.askedAt == r.askedAt &&
        s.heardAt == r.heardAt &&
        s.tcb.rcvNxt == r.tcb.rcvNxt && s.tcb.held.length == r.tcb.held.length && s.tcb == r.tcb then
      let kept := if r.used.length < s.used.length then r else s
      { kept with hasAll := r.hasAll || s.hasAll, isPruned := r.isPruned || s.isPruned } :: rest
    else s :: add rest r

/-- A segment for no connection (RFC 9293 3.10.7.1): "An incoming segment
containing a RST is discarded. An incoming segment not containing a RST
causes a RST to be sent in response." -/
def noConnection (t : Tcb) (p : Packet) : Tcb :=
  if p.seg.rst then t
  else match p.seg.ack with
    | some ack => t.owe (p.resetFor ack)
    | none =>
      let reset := p.resetFor ⟨0⟩
      t.owe { reset with seg := { reset.seg with ack := some (p.seg.seq.add p.seg.len) } }

/-- Whether `p` is for the connection of `t`, or for its LISTEN. -/
def isFor (t : Tcb) (p : Packet) : Bool :=
  match t.state with
  | .closed => false
  | .listen => true
  | _ => t.receives p

/-- Whether a CLOSE waits for the octets before it. "CLOSE-WAIT STATE: Queue
this request until all preceding SENDs have been segmentized; then send a FIN
segment, enter LAST-ACK state" (3.10.4): until its FIN goes the connection is
in CLOSE-WAIT. The specification enters LAST-ACK with the call. -/
def closeWaits (t : Tcb) : Bool :=
  t.state == .lastAck && SeqNum.dist t.dataStart t.sndNxt ≤ t.sendQueue.length

/-- Whether a STATUS call on `t` may say `s`. -/
def says (s : State) (t : Tcb) : Bool :=
  if closeWaits t then s == .closeWait else t.state == s

/-- Whether `a` has at least as many of the peer's octets as `b`: those in
order, then those held out of order. -/
def hasMore (a b : Reading) : Bool :=
  let holds := fun (r : Reading) => r.tcb.held.countP (·.isSome)
  if a.tcb.rcvNxt == b.tcb.rcvNxt then holds b ≤ holds a
  else SeqNum.slt b.tcb.rcvNxt a.tcb.rcvNxt

/-- The readings after `l`. -/
def after (ds : List Departure) (r : Reading) (l : Step) : List Reading :=
  let plain : List Tcb := match l.event with
    | .arrive p _ => if isFor r.tcb p then next [] r.tcb l.toLabel else [noConnection r.tcb p]
    | .receive res =>
      if closeWaits r.tcb then
        (Tcb.receive [] { r.tcb with state := .closeWait } res).map fun (t : Tcb) => { t with state := .lastAck }
      else next [] r.tcb l.toLabel
    | _ => next [] r.tcb l.toLabel
  let others := (ds.map fun d => (d, d.next r l)).filter (!·.2.isEmpty)
  let plain := if others.any (·.1.isInstead) then [] else plain
  let out : List Reading := plain.map (r.to l) ++ others.flatMap fun (d, rs) =>
    rs.map ({ · with used := r.used.insert d.title })
  let out := out.flatMap fun s => s :: if s.owed == r.owed then [] else
    (ds.filter (·.excuses r l)).map fun d => { s with owed := r.owed, used := s.used.insert d.title }
  -- They differ in what they hold of the one segment that came.
  if out.length < 2 then out
  else out.map fun s => { s with hasAll := s.hasAll && out.all (hasMore s) }

/-- The readings kept of `rs`: at most `most`, those with the most octets.
Dropping one is marked in the others, so that a run they refuse is one that
could not be judged. -/
def keep (most : Nat) (rs : List Reading) : List Reading :=
  if rs.length ≤ most then rs
  else ((rs.mergeSort hasMore).take most).map ({ · with isPruned := true })

/-- What a record is read with. -/
structure Rules where
  departures : List Departure
  /-- The most readings kept at one place. The specification lets every
  segment out of order be held or dropped, so their number doubles with
  each. -/
  most : Nat
  /-- Whether one order of the segments of a run of the stack is enough, where
  there is one. A record refused so is read again with every order. -/
  isQuick : Bool

/-- Whether `l` acknowledges all that came. Of what came every reading has all
or a part, so one that can do this too holds the same octets as `r`: none that
was dropped can go on. One that differed in something else, such as TS.Recent,
is not seen here; that can make a stop a refusal, never let a wrong stack
pass. -/
def Reading.settles (r : Reading) (l : Step) : Bool :=
  match l.event with
  | .transmit p => r.hasAll && r.tcb.held.isEmpty && p.seg.ack == some r.tcb.rcvNxt
  | _ => false

def step (rules : Rules) (rs : List Reading) (l : Step) : List Reading :=
  let out := rs.foldl (fun out r => (after rules.departures r l).foldl add out) []
  if out.any (·.settles l) then out.map ({ · with isPruned := false }) else keep rules.most out

/-- Every order of the segments taken and sent. `rows` has the readings after
the segments taken so far, one place for each number of segments sent. Gives
also the furthest place with a reading: segments taken, sent, a reading. -/
def orders (rules : Rules) (now : Instant) (iss : SeqNum) (taken sent : List Segment)
    (rs : List Reading) : List Reading × (Nat × Nat × List Reading) := Id.run do
  let along := fun (starts : List (List Reading)) => Id.run do
    -- `starts` are the readings that a segment just taken gives.
    let mut row := [starts.headD []]
    for (p, start) in sent.zip (starts.drop 1) do
      let moved := step rules (row.headD []) (p.goes now)
      row := moved.foldl add start :: row
    return row.reverse
  let further := fun (i : Nat) (row : List (List Reading)) (best : Nat × Nat × List Reading) =>
    row.zipIdx.foldl (init := best) fun best (cell, j) =>
      if !cell.isEmpty && i + j ≥ best.1 + best.2.1 then (i, j, cell) else best
  let mut row := along (rs :: sent.map fun _ => [])
  let mut best := further 0 row (0, 0, rs)
  let mut i := 0
  for p in taken do
    i := i + 1
    row := along (row.map fun cell => step rules cell (p.arrives now iss))
    best := further i row best
  return (row.getLastD [], best)

/-- The readings of `rs` in the state `s` that owe no ACK. A run of the stack
ends here, so what a segment in it draws has gone by now; one ACK may answer
several. -/
def inState (s : Option State) (rs : List Reading) : List Reading :=
  rs.filter fun r => r.owed.isNone && s.all (says · r.tcb)

/-- One order of the segments taken and sent that leads to a reading in the
state `s`, sending each as soon as it is allowed. Tries each place, a number
of segments taken and one of segments sent, once, so it may miss one that
`orders` finds. -/
partial def someOrder (rules : Rules) (now : Instant) (iss : SeqNum) (s : Option State)
    (taken sent : List Segment) (rs : List Reading) : StateM (List (Nat × Nat)) (List Reading) := do
  let here := (taken.length, sent.length)
  if rs.isEmpty || (← get).contains here then return []
  modify (here :: ·)
  match sent with
  | p :: rest =>
    let found ← someOrder rules now iss s taken rest (step rules rs (p.goes now))
    if !found.isEmpty then return found
  | [] => if taken.isEmpty then return inState s rs
  match taken with
  | p :: rest => someOrder rules now iss s rest sent (step rules rs (p.arrives now iss))
  | [] => return []

/-- A connection that ends with nothing taken from the link: TIME-WAIT is
over, or the host gave it up for a cause that shows (3.10.8). -/
def ended (rules : Rules) (now : Instant) (rs : List Reading) : List Reading :=
  rs.flatMap fun r =>
    after rules.departures r { now, event := .timeout .timeWait } ++
      (r.causes now).flatMap fun cause =>
        (after rules.departures r { now, event := .timeout .user }).map
          fun s => { s with used := s.used.insert cause }

def told (t : Tcb) : String :=
  s!"{repr t.state} SND.UNA={t.sndUna.val} SND.NXT={t.sndNxt.val} SND.WND={t.sndWnd} RCV.NXT={t.rcvNxt.val} RCV.WND={t.rcvWnd} queued={t.sendQueue.length} unread={t.received.length} held={t.held.length} MSS={t.sndMss}"

def toldEnd (s : Option State) (rs : List Reading) : String :=
  match rs with
  | { owed := some what, .. } :: rest =>
    if rest.all (·.owed.isSome) then s!"no ACK for {what}" else state
  | _ => state
where state := s.elim "no reading left" fun s => s!"state {repr s}"

def Seg.told (s : Seg) : String :=
  let flags := (if s.syn then "S" else "") ++ (if s.fin then "F" else "") ++ (if s.rst then "R" else "")
  s!"[{flags}] SEQ={s.seq.val} ACK={s.ack.map (·.val)} WND={s.wnd} LEN={s.text.length}"

/-- The readings after one entry, or why there is none. -/
def follow (rules : Rules) (rs : List Reading) (now : Instant) (iss : SeqNum) : Entry → Except String (List Reading)
  | .call e =>
    let e := match e with
      | .openActive le r _ res => .openActive le r iss res
      | e => e
    let out := step rules rs { now, event := e }
    let name := match e with
      | .openPassive .. | .openActive .. => "OPEN"
      | .send d _ => s!"SEND of {d.length} octets"
      | .receive (.ok d) => s!"RECEIVE that gave {d.length} octets"
      | .receive (.error e) => s!"RECEIVE that said {repr e}"
      | .close _ => "CLOSE"
      | .abort _ => "ABORT"
      | _ => "call"
    if out.isEmpty then .error name else .ok out
  | .options options => .ok (rs.map ({ · with options }))
  | .state s =>
    let out := inState s rs
    if out.isEmpty then .error (toldEnd s rs) else .ok out
  | .poll now taken sent s =>
    let quick := if rules.isQuick then (someOrder rules now iss s taken sent rs).run' [] else []
    if !quick.isEmpty then .ok quick else
    let (out, i, j, cell) := orders rules now iss taken sent rs
    let good := inState s out
    if !good.isEmpty then .ok good else
    let late := inState s (orders rules now iss taken sent (ended rules now rs)).1
    if !late.isEmpty then .ok late else
    let at_ := match cell with
      | r :: _ => s!" (in one reading of {cell.length}: {told r.tcb})"
      | [] => ""
    let what :=
      if i == taken.length && j == sent.length then toldEnd s cell
      else
        let next := fun (ps : List Segment) (k : Nat) =>
          ((ps[k]?).map (Seg.told ·.packet.seg)).getD "none"
        s!"after {i} of {taken.length} segments taken and {j} of {sent.length} sent; next taken {next taken i}, next sent {next sent j}"
    .error (what ++ at_)

def read (text : String) : Except String (List (SeqNum × Nat × Entry)) := do
  return isses (← entries (← ((text.splitOn "\n").filter (· != "")).mapM line))

/-- What the specification says of a record. -/
def judge (rules : Rules) (es : List (SeqNum × Nat × Entry)) : String := Id.run do
  let mut rs : List Reading := [{ tcb := {} }]
  let mut now : Instant := ⟨0⟩
  for (iss, n, e) in es do
    if let .poll at_ .. := e then now := at_
    match follow rules rs now iss e with
    | .ok next => rs := next
    | .error why =>
      let before := match rs with
        | r :: _ => told r.tcb
        | [] => ""
      let verdict := if rs.any (·.isPruned) then "stopped" else "refused"
      return s!"{verdict}\nline {n} at {now.micros} us: {why}; before it {before}"
  let used := rs.foldl (fun best r => if r.used.length < best.length then r.used else best)
    ((rs.map (·.used)).headD [])
  return "\n".intercalate ("allowed" :: used)

/-- `judge` in one order with few readings kept, which is fast and enough for
most records, and in every order for a record not allowed then. -/
def verdict (departures : List Departure) (record : List (SeqNum × Nat × Entry)) : String :=
  let quick := judge { departures, most := 2, isQuick := true } record
  if quick.startsWith "allowed" then quick else
  judge { departures, most := 8, isQuick := false } record

end Fictionet

/-- Its arguments are titles of departures to do without. Exits with 1 when the
record cannot be read. -/
def main (without : List String) : IO UInt32 := do
  let text ← (← IO.getStdin).readToEnd
  let departures := (Fictionet.departures ++ Fictionet.leftOut).filter fun d => !without.contains d.title
  match Fictionet.read text with
  | .ok record =>
    IO.println (Fictionet.verdict departures record)
    return 0
  | .error why =>
    IO.eprintln why
    return 1
