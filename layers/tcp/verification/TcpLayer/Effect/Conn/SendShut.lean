import FictionetLayerTcp

/-! # What a step keeps of who holds a row

`waiter row` says whose row it is. `SendShut row` says that no SEND can begin on it: it is
CLOSED, or its FIN is queued or sent. Only an OPEN opens the send side again: the other
functions that clear the FIN close the row, or return to LISTEN a row with no FIN, or accept a
SYN in LISTEN. `Keeps next row` says that a step keeps the first, except that a step that closes
the row ends its wait for an IPv6 address, never undoes the second, and leaves a CLOSED row
CLOSED. -/

open Aeneas Aeneas.Std fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}

/-- What says whose row it is: its generation, its IPv6 resolution marker, and whether the
application released it. -/
def waiter (row : conn.Conn B E) : Nat × U64 × Bool :=
  (row.generation.val, row.incarnation.wait_v6, row.orphaned)

/-- The send side is over: the row is CLOSED, or it is past LISTEN and its FIN is queued or
sent. -/
def sendShut (state : conn.State) (fin : conn.Fin) : Prop :=
  state = .Closed ∨ (state ≠ .Listen ∧ fin ≠ .None)

/-- `sendShut` of a row. -/
def SendShut (row : conn.Conn B E) : Prop :=
  sendShut row.incarnation.state row.incarnation.send.fin

/-- What the invariant says of the FIN where a CLOSE is refused: a row in LISTEN has none, and
a row in a state after our FIN has one. -/
def SendSide (row : conn.Conn B E) : Prop :=
  (row.incarnation.state = .Listen → row.incarnation.send.fin = .None) ∧
    (row.incarnation.state = .FinWait1 ∨ row.incarnation.state = .FinWait2 ∨
      row.incarnation.state = .Closing ∨ row.incarnation.state = .LastAck ∨
      row.incarnation.state = .TimeWait → row.incarnation.send.fin ≠ .None)

/-- What `Keeps` reads of a row. -/
def holder (row : conn.Conn B E) : (Nat × U64 × Bool) × conn.State × conn.Fin :=
  (waiter row, row.incarnation.state, row.incarnation.send.fin)

/-- `next` is held as `row` is, its send side is over if it was over on `row`, and it is CLOSED
if `row` was. -/
structure HolderKept (next row : (Nat × U64 × Bool) × conn.State × conn.Fin) : Prop where
  generation : next.1.1 = row.1.1
  orphaned : next.1.2.2 = row.1.2.2
  /-- A row the step leaves open waits as before. -/
  waits : next.2.1 ≠ .Closed → next.1.2.1 = row.1.2.1
  /-- A row the step closed waits for nothing (`Conn::close_row`); one it found CLOSED and did
  not close again is as it was. -/
  ended : next.2.1 = .Closed →
    next.1.2.1 = 0#u64 ∨ (row.2.1 = .Closed ∧ next.1.2.1 = row.1.2.1)
  shut : sendShut row.2.1 row.2.2 → sendShut next.2.1 next.2.2
  closed : row.2.1 = .Closed → next.2.1 = .Closed

/-- A step from `row` to `next` keeps who holds the row, and opens no send side. -/
abbrev Keeps (next row : conn.Conn B E) : Prop := HolderKept (holder next) (holder row)

theorem HolderKept.refl (row : (Nat × U64 × Bool) × conn.State × conn.Fin) : HolderKept row row :=
  ⟨rfl, rfl, fun _ => rfl, fun closed => .inr ⟨closed, rfl⟩, id, id⟩

theorem HolderKept.trans {last mid row : (Nat × U64 × Bool) × conn.State × conn.Fin}
    (late : HolderKept last mid) (early : HolderKept mid row) : HolderKept last row :=
  { generation := late.generation.trans early.generation
    orphaned := late.orphaned.trans early.orphaned
    waits := fun live =>
      (late.waits live).trans (early.waits fun closed => live (late.closed closed))
    ended := fun closed => by
      rcases late.ended closed with gone | ⟨midClosed, last⟩
      · exact .inl gone
      · rw [last]
        exact early.ended midClosed
    shut := fun over => late.shut (early.shut over)
    closed := fun closed => late.closed (early.closed closed) }

/-- A row that still waits after the step waited for the same address before it. -/
theorem HolderKept.same_wait {next row : (Nat × U64 × Bool) × conn.State × conn.Fin}
    (kept : HolderKept next row) (waiting : next.1.2.1 ≠ 0#u64) : next.1.2.1 = row.1.2.1 := by
  by_cases closed : next.2.1 = .Closed
  · exact ((kept.ended closed).resolve_left waiting).2
  · exact kept.waits closed

theorem Keeps.of_eq {next row : conn.Conn B E} (same : next = row) : Keeps next row := by
  rw [same]
  exact .refl _

/-- A step that keeps the state. -/
theorem Keeps.of_state {next row : conn.Conn B E} (waiter : waiter next = waiter row)
    (state : next.incarnation.state = row.incarnation.state)
    (shut : SendShut row → SendShut next) : Keeps next row :=
  ⟨congrArg (·.1) waiter, congrArg (·.2.2) waiter, fun _ => congrArg (·.2.1) waiter,
    fun closed => .inr ⟨state.symm.trans closed, congrArg (·.2.1) waiter⟩, shut, state.trans⟩

/-- A step that keeps the state and the FIN. -/
theorem Keeps.of_same {next row : conn.Conn B E} (waiter : waiter next = waiter row)
    (state : next.incarnation.state = row.incarnation.state)
    (fin : next.incarnation.send.fin = row.incarnation.send.fin) : Keeps next row :=
  .of_state waiter state (by unfold SendShut; rw [state, fin]; exact id)

/-- A step that leaves an open row open. -/
theorem Keeps.of_open {next row : conn.Conn B E} (waiter : waiter next = waiter row)
    (live : row.incarnation.state ≠ .Closed) (opened : next.incarnation.state ≠ .Closed)
    (shut : SendShut row → SendShut next) : Keeps next row :=
  ⟨congrArg (·.1) waiter, congrArg (·.2.2) waiter, fun _ => congrArg (·.2.1) waiter,
    fun closed => (opened closed).elim, shut, fun closed => (live closed).elim⟩

/-- A step from a row whose send side is not over. -/
theorem Keeps.of_unshut {next row : conn.Conn B E} (waiter : waiter next = waiter row)
    (opened : next.incarnation.state ≠ .Closed) (begins : ¬ SendShut row) : Keeps next row :=
  .of_open waiter (fun closed => begins (.inl closed)) opened fun over => (begins over).elim

/-- A step that closes the row: the wait of its connection ends. -/
theorem Keeps.of_closed {next row : conn.Conn B E}
    (generation : next.generation.val = row.generation.val) (orphaned : next.orphaned = row.orphaned)
    (closed : next.incarnation.state = .Closed) (gone : next.incarnation.wait_v6 = 0#u64) :
    Keeps next row :=
  ⟨generation, orphaned, fun live => (live closed).elim, fun _ => .inl gone, fun _ => .inl closed,
    fun _ => closed⟩

/-- A step of a row that is not CLOSED to a state past LISTEN, with its FIN. -/
theorem Keeps.of_live {next row : conn.Conn B E} (waiter : waiter next = waiter row)
    (live : row.incarnation.state ≠ .Closed) (opened : next.incarnation.state ≠ .Closed)
    (past : next.incarnation.state ≠ .Listen)
    (fin : next.incarnation.send.fin = row.incarnation.send.fin) : Keeps next row :=
  .of_open waiter live opened fun over =>
    .inr ⟨past, fun none => ((over.resolve_left live).2 (fin.symm.trans none))⟩

/-- `Keeps` of a row written out: its state and its FIN are as they were, or it is CLOSED, or the
state the step found says that the send side was not over, or still is. -/
macro "keeps_row" : tactic =>
  `(tactic| first
    | exact HolderKept.refl _
    | exact TcpEffect.Keeps.of_same rfl rfl rfl
    | exact TcpEffect.Keeps.of_closed rfl rfl rfl rfl
    | (refine TcpEffect.Keeps.of_open rfl ?_ ?_ ?_ <;>
        simp_all [TcpEffect.SendShut, TcpEffect.sendShut]))

end TcpEffect
