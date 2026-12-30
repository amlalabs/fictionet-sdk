import TcpLayer.Effect.Conn.DialStays
import TcpLayer.Effect.Seq.Max64

/-! # What a step keeps of who holds a row

`waiter row` says whose row it is. `SendShut row` says that no SEND can begin on it: it is
CLOSED, or its FIN is queued or sent. Only an OPEN opens the send side again: the other
functions that clear the FIN close the row, or return to LISTEN a row with no FIN, or accept a
SYN in LISTEN. `Keeps next row` says that a step keeps the first, except that a step that closes
the row ends its wait for an IPv6 address, never undoes the second, leaves a CLOSED row
CLOSED, with nothing unread if it had nothing unread, leaves nothing to send on a row in LISTEN
(`ListenEmpty`), moves neither RCV.NXT nor the right edge of the receive window back once the row is past
the handshake (`Synchronized`), unless it closes the row, does not move the start of the receive ring up: only a
RECEIVE does, and leaves a dial the number it has (`DialStays`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}

/-- What says whose row it is: its generation, its IPv6 resolution marker, and whether the
application released it. -/
def waiter (row : conn.Conn B E) : Nat × U128 × Bool :=
  (row.generation.val, row.incarnation.wait_v6, row.orphaned)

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

/-- A receive side: IRS, whether the peer's SYN turned timestamps on, RCV.NXT and the right edge of the window it
offered. -/
structure Received where
  irs : Nat
  stamps : conn.Stamps
  next : Nat
  edge : Nat

/-- One receive side after another of the same connection: neither RCV.NXT nor the edge moved back. -/
instance : Preorder Received where
  le a b := (a.irs, a.stamps) = (b.irs, b.stamps) ∧ a.next ≤ b.next ∧ a.edge ≤ b.edge
  le_refl _ := ⟨rfl, le_refl _, le_refl _⟩
  le_trans _ _ _ early late :=
    ⟨early.1.trans late.1, early.2.1.trans late.2.1, early.2.2.trans late.2.2⟩

/-- Where the receive side of a row is. -/
def received (row : conn.Conn B E) : Received :=
  ⟨row.incarnation.recv.irs.val, row.incarnation.agreed.stamps, row.incarnation.recv.next.val,
    row.incarnation.recv.edge.val⟩

theorem received_of_recv {next row : conn.Conn B E} (same : next.incarnation.recv = row.incarnation.recv)
    (stamps : next.incarnation.agreed.stamps = row.incarnation.agreed.stamps) : received row ≤ received next := by
  unfold received
  rw [same, stamps]

theorem le_of_add {a b c : U64} (run : a + b = ok c) : a.val ≤ c.val := by
  have sum := UScalar.add_equiv a b
  rw [run] at sum
  exact Nat.le.intro sum.2.1.symm

/-- A wider window. -/
theorem received_widened {row : conn.Conn B E} {candidate edge : U64}
    (run : seq.max64 row.incarnation.recv.edge candidate = ok edge) :
    received row ≤ received { row with incarnation.recv.edge := edge } :=
  ⟨rfl, le_refl _, (Nat.le_max_left _ _).trans_eq (max64_val run).symm⟩

/-- The fields `Keeps` reads: `waiter`, the state, the FIN, the lengths of the receive and send rings, the receive
side, the start of the receive ring, and the numbering. -/
abbrev Holder : Type :=
  (Nat × U128 × Bool) × conn.State × conn.Fin × Usize × Usize × Received × Usize × Numbering

/-- What `Keeps` reads of a row. -/
def holder (row : conn.Conn B E) : Holder :=
  (waiter row, row.incarnation.state, row.incarnation.send.fin, row.recv_buffer.len, row.send_buffer.len,
    received row, row.recv_buffer.start, numbering row)

/-- `next` is held as `row` is, its send side is over if it was over on `row`, and it is CLOSED
if `row` was, with nothing unread if `row` had nothing unread. In LISTEN it has nothing to send if
`row` had nothing there. -/
structure HolderKept (next row : Holder) : Prop where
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
  dial : DialStays (next.2.1, next.2.2.2.2.2.2.2) (row.2.1, row.2.2.2.2.2.2.2)

/-- A step from `row` to `next` keeps who holds the row, and opens no send side. -/
abbrev Keeps (next row : conn.Conn B E) : Prop := HolderKept (holder next) (holder row)

theorem HolderKept.refl (row : Holder) : HolderKept row row :=
  ⟨rfl, rfl, .inr rfl, id, id, fun _ => id, id,
    fun past => .inr ⟨past, le_refl _⟩, le_rfl, fun _ _ => rfl, .refl _⟩

theorem HolderKept.trans {last mid row : Holder} (late : HolderKept last mid) (early : HolderKept mid row) :
    HolderKept last row :=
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
    dial := late.dial.trans early.dial }

/-- A row that still waits after the step waited for the same address before it. -/
theorem HolderKept.same_wait {next row : Holder} (kept : HolderKept next row) (waiting : next.1.2.1 ≠ 0#u128) :
    next.1.2.1 = row.1.2.1 :=
  kept.marker.resolve_left waiting

theorem Keeps.of_eq {next row : conn.Conn B E} (same : next = row) : Keeps next row := by
  rw [same]
  exact .refl _

/-- The step leaves the start of the receive ring, or clears the ring. -/
macro "keeps_front" : tactic => `(tactic| first | exact le_rfl | exact Nat.zero_le _)

/-- A step that keeps the state. -/
theorem Keeps.of_state {next row : conn.Conn B E} (waiter : waiter next = waiter row)
    (state : next.incarnation.state = row.incarnation.state)
    (shut : SendShut row → SendShut next)
    (drained : row.recv_buffer.len = 0#usize → next.recv_buffer.len = 0#usize)
    (sent : row.incarnation.state = .Listen → row.send_buffer.len = 0#usize → next.send_buffer.len = 0#usize)
    (forward : received row ≤ received next)
    (front : next.recv_buffer.start.val ≤ row.recv_buffer.start.val := by keeps_front)
    (dial : DialStays (dialOf next) (dialOf row) := by keeps_dial) : Keeps next row :=
  ⟨congrArg (·.1) waiter, congrArg (·.2.2) waiter, .inr (congrArg (·.2.1) waiter), shut, state.trans, fun _ => drained,
    fun empty now => sent (state.symm.trans now) (empty (state.symm.trans now)),
    fun past => .inr ⟨state.symm.subst (motive := Synchronized) past, forward⟩, front, fun _ _ => congrArg (·.2.1) waiter, dial⟩

/-- A step that keeps the state and the FIN. -/
theorem Keeps.of_same {next row : conn.Conn B E} (waiter : waiter next = waiter row)
    (state : next.incarnation.state = row.incarnation.state)
    (fin : next.incarnation.send.fin = row.incarnation.send.fin)
    (drained : row.recv_buffer.len = 0#usize → next.recv_buffer.len = 0#usize)
    (sent : row.incarnation.state = .Listen → row.send_buffer.len = 0#usize → next.send_buffer.len = 0#usize)
    (forward : received row ≤ received next)
    (front : next.recv_buffer.start.val ≤ row.recv_buffer.start.val := by keeps_front)
    (dial : DialStays (dialOf next) (dialOf row) := by keeps_dial) : Keeps next row :=
  .of_state waiter state (by unfold SendShut; rw [state, fin]; exact id) drained sent forward front dial

/-- A step that leaves an open row open. -/
theorem Keeps.of_open {next row : conn.Conn B E} (waiter : waiter next = waiter row)
    (live : row.incarnation.state ≠ .Closed) (_opened : next.incarnation.state ≠ .Closed)
    (shut : SendShut row → SendShut next) (listening : ListenEmpty row → ListenEmpty next)
    (forward : Synchronized row.incarnation.state →
      Synchronized next.incarnation.state ∧ received row ≤ received next)
    (front : next.recv_buffer.start.val ≤ row.recv_buffer.start.val := by keeps_front)
    (dial : DialStays (dialOf next) (dialOf row) := by keeps_dial) : Keeps next row :=
  ⟨congrArg (·.1) waiter, congrArg (·.2.2) waiter, .inr (congrArg (·.2.1) waiter), shut, fun closed => (live closed).elim,
    fun closed => (live closed).elim, listening, .inr ∘ forward, front, fun _ _ => congrArg (·.2.1) waiter, dial⟩

/-- A step from a row before the handshake is over, whose send side is not over. -/
theorem Keeps.of_unshut {next row : conn.Conn B E} (waiter : waiter next = waiter row)
    (opened : next.incarnation.state ≠ .Closed) (begins : ¬ SendShut row)
    (early : ¬ Synchronized row.incarnation.state) (listening : ListenEmpty next)
    (front : next.recv_buffer.start.val ≤ row.recv_buffer.start.val := by keeps_front)
    (dial : DialStays (dialOf next) (dialOf row) := by keeps_dial) : Keeps next row :=
  .of_open waiter (fun closed => begins (.inl closed)) opened (fun over => (begins over).elim) (fun _ => listening)
    (fun past => (early past).elim) front dial

/-- A step that closes the row: the wait of its connection ends. -/
theorem Keeps.of_closed {next row : conn.Conn B E}
    (generation : next.generation.val = row.generation.val) (orphaned : next.orphaned = row.orphaned)
    (closed : next.incarnation.state = .Closed) (gone : next.incarnation.wait_v6 = 0#u128)
    (drained : row.recv_buffer.len = 0#usize → next.recv_buffer.len = 0#usize)
    (front : next.recv_buffer.start.val ≤ row.recv_buffer.start.val := by keeps_front)
    (dial : DialStays (dialOf next) (dialOf row) := by keeps_dial) : Keeps next row :=
  ⟨generation, orphaned, .inl gone, fun _ => .inl closed,
    fun _ => closed, fun _ => drained, fun _ now => (nomatch closed.symm.trans now), fun _ => .inl closed, front,
    fun _ live => (live closed).elim, dial⟩

/-- A step of a row that is not CLOSED to a state past LISTEN, with its FIN. -/
theorem Keeps.of_live {next row : conn.Conn B E} (waiter : waiter next = waiter row)
    (live : row.incarnation.state ≠ .Closed) (opened : next.incarnation.state ≠ .Closed)
    (past : next.incarnation.state ≠ .Listen)
    (fin : next.incarnation.send.fin = row.incarnation.send.fin)
    (forward : Synchronized row.incarnation.state →
      Synchronized next.incarnation.state ∧ received row ≤ received next)
    (front : next.recv_buffer.start.val ≤ row.recv_buffer.start.val := by keeps_front)
    (dial : DialStays (dialOf next) (dialOf row) := by keeps_dial) : Keeps next row :=
  .of_open waiter live opened
    (fun over => .inr ⟨past, fun none => ((over.resolve_left live).2 (fin.symm.trans none))⟩)
    (fun _ listening => (past listening).elim) forward front dial

/-- A step of an opening connection that keeps its state and its FIN, wherever its receive side starts. -/
theorem Keeps.of_opening {next row : conn.Conn B E} (waiter : waiter next = waiter row)
    (state : next.incarnation.state = row.incarnation.state)
    (fin : next.incarnation.send.fin = row.incarnation.send.fin)
    (opening : row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived)
    (front : next.recv_buffer.start.val ≤ row.recv_buffer.start.val := by keeps_front)
    (dial : DialStays (dialOf next) (dialOf row) := by keeps_dial) : Keeps next row := by
  have live : row.incarnation.state ≠ .Closed ∧ row.incarnation.state ≠ .Listen := by
    rcases opening with now | now <;> rw [now] <;> exact ⟨nofun, nofun⟩
  exact .of_live waiter live.1 (state ▸ live.1) (state ▸ live.2) fin
    (fun past => (opening.elim past.2.2.1 past.2.2.2).elim) front dial

/-- Text for a row that was not CLOSED: what the receive buffer of `next` holds is free. -/
theorem Keeps.of_text {next mid row : conn.Conn B E} (live : row.incarnation.state ≠ .Closed)
    (kept : Keeps mid row) (same : waiter next = waiter mid)
    (state : next.incarnation.state = mid.incarnation.state)
    (fin : next.incarnation.send.fin = mid.incarnation.send.fin)
    (sent : next.send_buffer.len = mid.send_buffer.len) (forward : received mid ≤ received next)
    (front : next.recv_buffer.start.val ≤ mid.recv_buffer.start.val := by keeps_front)
    (dial : DialStays (dialOf next) (dialOf mid) := by keeps_dial) : Keeps next row where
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
  dial := dial.trans kept.dial

/-- The receive side is where it was, or RCV.NXT moved over the text just added to it. -/
macro "receive_moved" : tactic =>
  `(tactic| first
    | exact le_refl _
    | (refine ⟨rfl, ?_, le_refl _⟩; apply TcpEffect.le_of_add; assumption))

/-- `Keeps` of a row written out: its state, its FIN and what it has to send are as they were, or it is
CLOSED, or the state the step found says that the send side was not over, or still is. -/
macro "keeps_row" : tactic =>
  `(tactic| first
    | exact HolderKept.refl _
    | exact TcpEffect.Keeps.of_same rfl rfl rfl id (fun _ => id) (le_refl _)
    | exact TcpEffect.Keeps.of_closed rfl rfl rfl rfl id
    | (refine TcpEffect.Keeps.of_open rfl ?_ ?_ ?_ ?_ ?_ <;>
        simp_all [TcpEffect.SendShut, TcpEffect.sendShut, TcpEffect.ListenEmpty, TcpEffect.Synchronized,
          TcpEffect.received]))

end TcpEffect
