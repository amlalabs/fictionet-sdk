import TcpLayer.Effect.Conn.DialStays
import TcpLayer.Effect.Conn.Named
import TcpLayer.Effect.Seq.Max64

/-! # What a step keeps of who holds a row

`waiter row` says whose row it is. `SendShut row` says that no SEND can begin on it: it is CLOSED, or its FIN is queued or sent.
Only an OPEN opens the send side again: the other functions that clear the FIN close the row, or return to LISTEN a row with no
FIN, or accept a SYN in LISTEN. `Keeps next row` says that a step keeps the first, except that a step that closes the row ends its
wait for an IPv6 address, never undoes the second, leaves a CLOSED row CLOSED, with nothing unread if it had nothing unread,
leaves nothing to send on a row in LISTEN (`ListenEmpty`), moves neither RCV.NXT nor the right edge of the receive window back
once the row is past the handshake (`Synchronized`), unless it closes the row, does not move the start of the receive ring up:
only a RECEIVE does, and leaves a dial the number it has (`DialStays`). A connection between two sockets was between them before,
and a row comes to owe a reset only as it closes: that of its own connection (`PairKept`). `opens` names the pairs that the step
may open a connection for. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}

/-- The send side is over: the row is CLOSED, or it is past LISTEN and its FIN is queued or
sent. -/
def sendShut (state : conn.State) (fin : conn.Fin) : Prop :=
  state = .Closed ∨ (state ≠ .Listen ∧ fin ≠ .None)

/-- `sendShut` of a row. -/
def SendShut (row : conn.Conn B E) : Prop :=
  sendShut row.incarnation.state row.incarnation.send.fin

/-- A row in LISTEN has nothing to send: a SEND is refused there, and `Conn::listen_again` empties the
send buffer of a row that returns to LISTEN. -/
def ListenEmpty (row : conn.Conn B E) : Prop :=
  row.incarnation.state = .Listen → row.send_buffer.len = 0#usize

/-- What the invariant says of the FIN where a CLOSE is refused: a row in LISTEN has none, and
a row in a state after our FIN has one. -/
def SendSide (row : conn.Conn B E) : Prop :=
  (row.incarnation.state = .Listen → row.incarnation.send.fin = .None) ∧
    (row.incarnation.state = .FinWait1 ∨ row.incarnation.state = .FinWait2 ∨
      row.incarnation.state = .Closing ∨ row.incarnation.state = .LastAck ∨
      row.incarnation.state = .TimeWait → row.incarnation.send.fin ≠ .None)

/-- A state past the handshake that is not CLOSED. -/
def Synchronized (state : conn.State) : Prop :=
  state ≠ .Closed ∧ state ≠ .Listen ∧ state ≠ .SynSent ∧ state ≠ .SynReceived

/-- A state between two sockets. -/
def Paired (state : conn.State) : Prop := state ≠ .Closed ∧ state ≠ .Listen

/-- The two sockets of the connection that the reset ends. -/
def resetEnds : conn.Reset → Option conn.Ends
  | .None => none
  | .Owed ends .. => some ends

/-- The state of a row, its sockets and the reset it owes. -/
def pairOf (row : conn.Conn B E) : conn.State × conn.Ends × conn.Reset :=
  (row.incarnation.state, row.incarnation.ends, row.reset)

/-- What a step keeps of the connection of a row and of the reset it owes, where it opens connections for the pairs
`opens`. A row that comes to owe a reset is closed. -/
structure PairKept (opens : conn.Ends → Prop) (next row : conn.State × conn.Ends × conn.Reset) : Prop where
  live : Paired next.1 → (Paired row.1 ∧ next.2.1 = row.2.1) ∨ opens next.2.1
  owes : ∀ ends, resetEnds next.2.2 = some ends →
    resetEnds row.2.2 = some ends ∨ next.1 = .Closed ∧ ((Paired row.1 ∧ ends = row.2.1) ∨ opens ends)

variable {opens : conn.Ends → Prop}

theorem PairKept.refl (row : conn.State × conn.Ends × conn.Reset) : PairKept opens row row :=
  ⟨fun live => .inl ⟨live, rfl⟩, fun _ => .inl⟩

theorem PairKept.trans {last mid row : conn.State × conn.Ends × conn.Reset} (late : PairKept opens last mid)
    (early : PairKept opens mid row) (closed : mid.1 = .Closed → last.1 = .Closed) : PairKept opens last row where
  live now := (late.live now).elim (fun ⟨there, same⟩ =>
    (early.live there).imp (fun ⟨first, was⟩ => ⟨first, same.trans was⟩) (same ▸ ·)) .inr
  owes ends owed := by
    rcases late.owes ends owed with still | ⟨made, ⟨there, rfl⟩ | opened⟩
    · exact (early.owes ends still).imp_right (.imp_left closed)
    · exact .inr ⟨made, early.live there⟩
    · exact .inr ⟨made, .inr opened⟩

theorem PairKept.mono {more : conn.Ends → Prop} {next row : conn.State × conn.Ends × conn.Reset}
    (kept : PairKept opens next row) (sub : ∀ ends, opens ends → more ends) : PairKept more next row :=
  ⟨fun now => (kept.live now).imp_right (sub _),
    fun ends owed => (kept.owes ends owed).imp_right (.imp_right (.imp_right (sub _)))⟩

/-- A step that leaves the sockets and the reset, and opens nothing. -/
theorem PairKept.of_same {next row : conn.Conn B E}
    (live : Paired next.incarnation.state → Paired row.incarnation.state)
    (ends : next.incarnation.ends = row.incarnation.ends)
    (reset : ∀ ends, resetEnds next.reset = some ends → resetEnds row.reset = some ends) :
    PairKept opens (pairOf next) (pairOf row) :=
  ⟨fun now => .inl ⟨live now, ends⟩, fun ends owed => .inl (reset ends owed)⟩

/-- What came from the peer: IRS, whether its SYN turned timestamps on, RCV.NXT, the right edge of the window offered to it, and
whether it acknowledged our SYN. -/
structure Received where
  irs : Nat
  stamps : conn.Stamps
  next : Nat
  edge : Nat
  answered : Prop

/-- What came from the peer later on the same connection: neither RCV.NXT nor the edge moved back, and our SYN stays
acknowledged. -/
instance : Preorder Received where
  le a b := (a.irs, a.stamps) = (b.irs, b.stamps) ∧ a.next ≤ b.next ∧ a.edge ≤ b.edge ∧ (a.answered → b.answered)
  le_refl _ := ⟨rfl, le_refl _, le_refl _, id⟩
  le_trans _ _ _ early late :=
    ⟨early.1.trans late.1, early.2.1.trans late.2.1, early.2.2.1.trans late.2.2.1, late.2.2.2 ∘ early.2.2.2⟩

/-- The peer acknowledged our SYN: SND.UNA is past ISS. -/
def SynAnswered (row : conn.Conn B E) : Prop := row.incarnation.send.iss.val < row.incarnation.send.una.val

/-- What came from the peer of a row. -/
def received (row : conn.Conn B E) : Received :=
  ⟨row.incarnation.recv.irs.val, row.incarnation.agreed.stamps, row.incarnation.recv.next.val,
    row.incarnation.recv.edge.val, SynAnswered row⟩

theorem received_of_recv {next row : conn.Conn B E} (same : next.incarnation.recv = row.incarnation.recv)
    (stamps : next.incarnation.agreed.stamps = row.incarnation.agreed.stamps)
    (answered : SynAnswered row → SynAnswered next := by exact id) : received row ≤ received next := by
  unfold received
  rw [same, stamps]
  exact ⟨rfl, le_rfl, le_rfl, answered⟩

theorem le_of_add {a b c : U64} (run : a + b = ok c) : a.val ≤ c.val := by
  have sum := UScalar.add_equiv a b
  rw [run] at sum
  exact Nat.le.intro sum.2.1.symm

/-- A wider window. -/
theorem received_widened {row : conn.Conn B E} {candidate edge : U64}
    (run : seq.max64 row.incarnation.recv.edge candidate = ok edge) :
    received row ≤ received { row with incarnation.recv.edge := edge } :=
  ⟨rfl, le_refl _, (Nat.le_max_left _ _).trans_eq (max64_val run).symm, id⟩

/-- The fields `Keeps` reads: `waiter`, the state, the FIN, the lengths of the receive and send rings, the receive
side, the start of the receive ring, the two sockets with the reset that is owed, and the numbering. -/
abbrev Holder : Type :=
  (Nat × U128 × Bool) × conn.State × conn.Fin × Usize × Usize × Received × Usize × (conn.Ends × conn.Reset) × Numbering

/-- What `Keeps` reads of a row. -/
def holder (row : conn.Conn B E) : Holder :=
  (waiter row, row.incarnation.state, row.incarnation.send.fin, row.recv_buffer.len, row.send_buffer.len,
    received row, row.recv_buffer.start, (row.incarnation.ends, row.reset), numbering row)

/-- `next` is held as `row` is, its send side is over if it was over on `row`, and it is CLOSED
if `row` was, with nothing unread if `row` had nothing unread. In LISTEN it has nothing to send if
`row` had nothing there. -/
structure HolderKept (next row : Holder) (opens : conn.Ends → Prop := fun _ => False) : Prop where
  generation : next.1.1 = row.1.1
  orphaned : next.1.2.2 = row.1.2.2
  /-- The resolution marker is either unchanged or cleared. -/
  marker : next.1.2.1 = 0#u128 ∨ next.1.2.1 = row.1.2.1
  shut : sendShut row.2.1 row.2.2.1 → sendShut next.2.1 next.2.2.1
  closed : row.2.1 = .Closed → next.2.1 = .Closed
  /-- No text comes to a CLOSED row. -/
  drained : row.2.1 = .Closed → row.2.2.2.1 = 0#usize → next.2.2.2.1 = 0#usize
  /-- `ListenEmpty` holds after the step if it held before. -/
  listening : (row.2.1 = .Listen → row.2.2.2.2.1 = 0#usize) → next.2.1 = .Listen → next.2.2.2.2.1 = 0#usize
  /-- RFC 9293 3.8.6: "A TCP receiver SHOULD NOT shrink the window, i.e., move the right window edge to the left". -/
  forward : Synchronized row.2.1 →
    next.2.1 = .Closed ∨ Synchronized next.2.1 ∧ row.2.2.2.2.2.1 ≤ next.2.2.2.2.2.1
  /-- The start of the receive ring stays, or the ring was cleared. -/
  front : next.2.2.2.2.2.2.1.val ≤ row.2.2.2.2.2.2.1.val
  /-- A connection past the handshake keeps its wait until it closes. -/
  active_waits : Synchronized row.2.1 → next.2.1 ≠ .Closed → next.1.2.1 = row.1.2.1
  pair : PairKept opens (next.2.1, next.2.2.2.2.2.2.2.1) (row.2.1, row.2.2.2.2.2.2.2.1)
  dial : DialStays (next.2.1, next.2.2.2.2.2.2.2.2) (row.2.1, row.2.2.2.2.2.2.2.2)

/-- A step from `row` to `next` keeps who holds the row, and opens no send side. -/
abbrev Keeps (next row : conn.Conn B E) (opens : conn.Ends → Prop := fun _ => False) : Prop :=
  HolderKept (holder next) (holder row) opens

theorem HolderKept.refl (row : Holder) : HolderKept row row opens :=
  ⟨rfl, rfl, .inr rfl, id, id, fun _ => id, id,
    fun past => .inr ⟨past, le_refl _⟩, le_rfl, fun _ _ => rfl, .refl _, .refl _⟩

theorem HolderKept.mono {next row : Holder} {more : conn.Ends → Prop} (kept : HolderKept next row opens)
    (sub : ∀ ends, opens ends → more ends) : HolderKept next row more := { kept with pair := kept.pair.mono sub }

theorem HolderKept.trans {last mid row : Holder} (late : HolderKept last mid opens)
    (early : HolderKept mid row opens) : HolderKept last row opens :=
  { generation := late.generation.trans early.generation
    orphaned := late.orphaned.trans early.orphaned
    marker := late.marker.elim Or.inl fun same => early.marker.imp (same.trans ·) (same.trans ·)
    shut := fun over => late.shut (early.shut over)
    closed := fun closed => late.closed (early.closed closed)
    drained := fun closed empty => late.drained (early.closed closed) (early.drained closed empty)
    listening := fun empty => late.listening (early.listening empty)
    forward := fun past => (early.forward past).elim (.inl ∘ late.closed) fun ⟨mid, first⟩ =>
      (late.forward mid).imp_right (.imp_right first.trans)
    front := late.front.trans early.front
    active_waits := fun active live =>
      have midLive : mid.2.1 ≠ .Closed := fun gone => live (late.closed gone)
      have midActive := ((early.forward active).resolve_left midLive).1
      (late.active_waits midActive live).trans (early.active_waits active midLive)
    pair := late.pair.trans early.pair late.closed
    dial := late.dial.trans early.dial }

/-- A row that still waits after the step waited for the same address before it. -/
theorem HolderKept.same_wait {next row : Holder} (kept : HolderKept next row opens) (waiting : next.1.2.1 ≠ 0#u128) :
    next.1.2.1 = row.1.2.1 :=
  kept.marker.resolve_left waiting

theorem Keeps.of_eq {next row : conn.Conn B E} (same : next = row) : Keeps next row opens := by
  rw [same]
  exact .refl _

/-- The step leaves the start of the receive ring, or clears the ring. -/
macro "keeps_front" : tactic => `(tactic| first | exact le_rfl | exact Nat.zero_le _)

/-- The step leaves the reset that the row owes, or takes it. -/
macro "keeps_reset" : tactic => `(tactic| first | exact fun _ => id | exact nofun)

/-- A step that keeps the state. -/
theorem Keeps.of_state {next row : conn.Conn B E} (waiter : waiter next = waiter row)
    (state : next.incarnation.state = row.incarnation.state)
    (shut : SendShut row → SendShut next)
    (drained : row.recv_buffer.len = 0#usize → next.recv_buffer.len = 0#usize)
    (sent : row.incarnation.state = .Listen → row.send_buffer.len = 0#usize → next.send_buffer.len = 0#usize)
    (forward : received row ≤ received next)
    (front : next.recv_buffer.start.val ≤ row.recv_buffer.start.val := by keeps_front)
    (ends : next.incarnation.ends = row.incarnation.ends := by rfl)
    (reset : ∀ ends, resetEnds next.reset = some ends → resetEnds row.reset = some ends := by keeps_reset)
    (dial : DialStays (dialOf next) (dialOf row) := by keeps_dial) :
    Keeps next row opens :=
  ⟨congrArg (·.1) waiter, congrArg (·.2.2) waiter, .inr (congrArg (·.2.1) waiter), shut, state.trans, fun _ => drained,
    fun empty now => sent (state.symm.trans now) (empty (state.symm.trans now)),
    fun past => .inr ⟨state.symm.subst (motive := Synchronized) past, forward⟩, front, fun _ _ => congrArg (·.2.1) waiter,
    .of_same (state ▸ ·) ends reset, dial⟩

/-- A step that keeps the state and the FIN. -/
theorem Keeps.of_same {next row : conn.Conn B E} (waiter : waiter next = waiter row)
    (state : next.incarnation.state = row.incarnation.state)
    (fin : next.incarnation.send.fin = row.incarnation.send.fin)
    (drained : row.recv_buffer.len = 0#usize → next.recv_buffer.len = 0#usize)
    (sent : row.incarnation.state = .Listen → row.send_buffer.len = 0#usize → next.send_buffer.len = 0#usize)
    (forward : received row ≤ received next)
    (front : next.recv_buffer.start.val ≤ row.recv_buffer.start.val := by keeps_front)
    (ends : next.incarnation.ends = row.incarnation.ends := by rfl)
    (reset : ∀ ends, resetEnds next.reset = some ends → resetEnds row.reset = some ends := by keeps_reset)
    (dial : DialStays (dialOf next) (dialOf row) := by keeps_dial) :
    Keeps next row opens :=
  .of_state waiter state (by unfold SendShut; rw [state, fin]; exact id) drained sent forward front ends reset dial

/-- `Keeps.of_same` of a step that keeps what `named` reads. -/
theorem Keeps.of_named {next row : conn.Conn B E} (same : named next = named row)
    (state : next.incarnation.state = row.incarnation.state)
    (fin : next.incarnation.send.fin = row.incarnation.send.fin)
    (drained : row.recv_buffer.len = 0#usize → next.recv_buffer.len = 0#usize)
    (sent : row.incarnation.state = .Listen → row.send_buffer.len = 0#usize → next.send_buffer.len = 0#usize)
    (forward : received row ≤ received next)
    (front : next.recv_buffer.start.val ≤ row.recv_buffer.start.val)
    (dial : DialStays (dialOf next) (dialOf row) := by keeps_dial) : Keeps next row opens :=
  .of_same (congrArg (·.1) same) state fin drained sent forward front (congrArg (·.2.1) same)
    (fun _ => (congrArg (fun row => resetEnds row.2.2) same).symm.trans) dial

/-- A step that leaves an open row open. -/
theorem Keeps.of_open {next row : conn.Conn B E} (waiter : waiter next = waiter row)
    (live : row.incarnation.state ≠ .Closed) (_opened : next.incarnation.state ≠ .Closed)
    (shut : SendShut row → SendShut next) (listening : ListenEmpty row → ListenEmpty next)
    (forward : Synchronized row.incarnation.state →
      Synchronized next.incarnation.state ∧ received row ≤ received next)
    (paired : Paired next.incarnation.state → Paired row.incarnation.state)
    (front : next.recv_buffer.start.val ≤ row.recv_buffer.start.val := by keeps_front)
    (ends : next.incarnation.ends = row.incarnation.ends := by rfl)
    (reset : ∀ ends, resetEnds next.reset = some ends → resetEnds row.reset = some ends := by keeps_reset)
    (dial : DialStays (dialOf next) (dialOf row) := by keeps_dial) :
    Keeps next row opens :=
  ⟨congrArg (·.1) waiter, congrArg (·.2.2) waiter, .inr (congrArg (·.2.1) waiter), shut, fun closed => (live closed).elim,
    fun closed => (live closed).elim, listening, .inr ∘ forward, front, fun _ _ => congrArg (·.2.1) waiter,
    .of_same paired ends reset, dial⟩

/-- A step from a row before the handshake is over, whose send side is not over. -/
theorem Keeps.of_unshut {next row : conn.Conn B E} (waiter : waiter next = waiter row)
    (begins : ¬ SendShut row) (early : ¬ Synchronized row.incarnation.state) (listening : ListenEmpty next)
    (pair : PairKept opens (pairOf next) (pairOf row))
    (front : next.recv_buffer.start.val ≤ row.recv_buffer.start.val := by keeps_front)
    (dial : DialStays (dialOf next) (dialOf row) := by keeps_dial) : Keeps next row opens :=
  ⟨congrArg (·.1) waiter, congrArg (·.2.2) waiter, .inr (congrArg (·.2.1) waiter),
    fun over => (begins over).elim, fun closed => (begins (.inl closed)).elim,
    fun closed => (begins (.inl closed)).elim, fun _ => listening, fun past => (early past).elim, front,
    fun past => (early past).elim, pair, dial⟩

/-- The step leaves the reset that a row owes, or takes it, as it closes the row. -/
macro "keeps_last_reset" : tactic => `(tactic| first | exact fun _ => .inl | exact nofun)

/-- A step that closes the row: the wait of its connection ends, and it may leave the reset of the connection owed. -/
theorem Keeps.of_closed {next row : conn.Conn B E}
    (generation : next.generation.val = row.generation.val) (orphaned : next.orphaned = row.orphaned)
    (closed : next.incarnation.state = .Closed) (gone : next.incarnation.wait_v6 = 0#u128)
    (drained : row.recv_buffer.len = 0#usize → next.recv_buffer.len = 0#usize)
    (front : next.recv_buffer.start.val ≤ row.recv_buffer.start.val := by keeps_front)
    (reset : ∀ ends, resetEnds next.reset = some ends → resetEnds row.reset = some ends ∨
      Paired row.incarnation.state ∧ ends = row.incarnation.ends := by keeps_last_reset)
    (dial : DialStays (dialOf next) (dialOf row) := by keeps_dial) :
    Keeps next row opens :=
  ⟨generation, orphaned, .inl gone, fun _ => .inl closed,
    fun _ => closed, fun _ => drained, fun _ now => (nomatch closed.symm.trans now), fun _ => .inl closed, front,
    fun _ live => (live closed).elim,
    ⟨fun now => (now.1 closed).elim, fun ends owed => (reset ends owed).imp_right fun own => ⟨closed, .inl own⟩⟩, dial⟩

/-- A step of a connection between two sockets that leaves it between them, with its FIN. -/
theorem Keeps.of_live {next row : conn.Conn B E} (waiter : waiter next = waiter row)
    (live : Paired row.incarnation.state) (opened : Paired next.incarnation.state)
    (fin : next.incarnation.send.fin = row.incarnation.send.fin)
    (forward : Synchronized row.incarnation.state →
      Synchronized next.incarnation.state ∧ received row ≤ received next)
    (front : next.recv_buffer.start.val ≤ row.recv_buffer.start.val := by keeps_front)
    (ends : next.incarnation.ends = row.incarnation.ends := by rfl)
    (reset : ∀ ends, resetEnds next.reset = some ends → resetEnds row.reset = some ends := by keeps_reset)
    (dial : DialStays (dialOf next) (dialOf row) := by keeps_dial) :
    Keeps next row opens :=
  .of_open waiter live.1 opened.1
    (fun over => .inr ⟨opened.2, fun none => ((over.resolve_left live.1).2 (fin.symm.trans none))⟩)
    (fun _ listening => (opened.2 listening).elim) forward (fun _ => live) front ends reset dial

/-- A step of a connection to a state past the handshake, with its FIN. -/
theorem Keeps.of_synced {next row : conn.Conn B E} (waiter : waiter next = waiter row)
    (live : Paired row.incarnation.state) (past : Synchronized next.incarnation.state)
    (fin : next.incarnation.send.fin = row.incarnation.send.fin) (forward : received row ≤ received next)
    (front : next.recv_buffer.start.val ≤ row.recv_buffer.start.val := by keeps_front)
    (ends : next.incarnation.ends = row.incarnation.ends := by rfl)
    (reset : ∀ ends, resetEnds next.reset = some ends → resetEnds row.reset = some ends := by keeps_reset)
    (dial : DialStays (dialOf next) (dialOf row) := by keeps_dial) :
    Keeps next row opens :=
  .of_live waiter live ⟨past.1, past.2.1⟩ fin (fun _ => ⟨past, forward⟩) front ends reset dial

/-- A step of an opening connection that keeps its state and its FIN, wherever its receive side starts. -/
theorem Keeps.of_opening {next row : conn.Conn B E} (waiter : waiter next = waiter row)
    (state : next.incarnation.state = row.incarnation.state)
    (fin : next.incarnation.send.fin = row.incarnation.send.fin)
    (opening : row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived)
    (front : next.recv_buffer.start.val ≤ row.recv_buffer.start.val := by keeps_front)
    (ends : next.incarnation.ends = row.incarnation.ends := by rfl)
    (reset : ∀ ends, resetEnds next.reset = some ends → resetEnds row.reset = some ends := by keeps_reset)
    (dial : DialStays (dialOf next) (dialOf row) := by keeps_dial) :
    Keeps next row opens := by
  have live : Paired row.incarnation.state := by
    rcases opening with now | now <;> rw [now] <;> exact ⟨nofun, nofun⟩
  exact .of_live waiter live (state ▸ live) fin
    (fun past => (opening.elim past.2.2.1 past.2.2.2).elim) front ends reset dial

/-- Text for a row that was not CLOSED: what the receive buffer of `next` holds is free. -/
theorem Keeps.of_text {next mid row : conn.Conn B E} (live : row.incarnation.state ≠ .Closed)
    (kept : Keeps mid row opens) (same : waiter next = waiter mid)
    (state : next.incarnation.state = mid.incarnation.state)
    (fin : next.incarnation.send.fin = mid.incarnation.send.fin)
    (sent : next.send_buffer.len = mid.send_buffer.len) (forward : received mid ≤ received next)
    (front : next.recv_buffer.start.val ≤ mid.recv_buffer.start.val := by keeps_front)
    (ends : next.incarnation.ends = mid.incarnation.ends := by rfl)
    (reset : ∀ ends, resetEnds next.reset = some ends → resetEnds mid.reset = some ends := by keeps_reset)
    (dial : DialStays (dialOf next) (dialOf mid) := by keeps_dial) :
    Keeps next row opens where
  generation := (congrArg (·.1) same).trans kept.generation
  orphaned := (congrArg (·.2.2) same).trans kept.orphaned
  active_waits active still :=
    (congrArg (·.2.1) same).trans (kept.active_waits active (fun gone => still (state.trans gone)))
  marker := by
    have sameMarker := congrArg (·.2.1) same
    exact kept.marker.imp (sameMarker.trans ·) (sameMarker.trans ·)
  shut over := by
    show sendShut next.incarnation.state next.incarnation.send.fin
    rw [state, fin]
    exact kept.shut over
  closed was := (live was).elim
  drained was := (live was).elim
  listening empty now := sent.trans (kept.listening empty (state.symm.trans now))
  forward past := (kept.forward past).imp state.trans
    (.imp (state.symm.subst (motive := Synchronized)) (le_trans · forward))
  front := front.trans kept.front
  pair := (PairKept.of_same (state ▸ ·) ends reset).trans kept.pair state.trans
  dial := dial.trans kept.dial

/-- The receive side is where it was, or RCV.NXT moved over the text just added to it. -/
macro "receive_moved" : tactic =>
  `(tactic| first
    | exact le_refl _
    | (refine ⟨rfl, ?_, le_refl _, id⟩; apply TcpEffect.le_of_add; assumption))

/-- `Keeps` of a row written out: its state, its FIN and what it has to send are as they were, or it is
CLOSED, or the state the step found says that the send side was not over, or still is. -/
macro "keeps_row" : tactic =>
  `(tactic| first
    | exact HolderKept.refl _
    | exact TcpEffect.Keeps.of_same rfl rfl rfl id (fun _ => id) (le_refl _)
    | exact TcpEffect.Keeps.of_closed rfl rfl rfl rfl id
    | (refine TcpEffect.Keeps.of_open rfl ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp_all [TcpEffect.Paired, TcpEffect.SendShut, TcpEffect.sendShut,
          TcpEffect.ListenEmpty, TcpEffect.Synchronized, TcpEffect.received, TcpEffect.SynAnswered]))

end TcpEffect
