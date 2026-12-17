import FictionetLayerTcp

/-! # What a step keeps of who holds a row

`waiter row` says whose row it is. `SendShut row` says that no SEND can begin on it: it is
CLOSED, or its FIN is queued or sent. Only an OPEN opens the send side again: the other
functions that clear the FIN close the row, or return to LISTEN a row with no FIN, or accept a
SYN in LISTEN. `Keeps next row` says that a step keeps the first and never undoes the second. -/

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

/-- `next` is held as `row` is, and its send side is over if it was over on `row`. -/
structure HolderKept (next row : (Nat × U64 × Bool) × conn.State × conn.Fin) : Prop where
  waiter : next.1 = row.1
  shut : sendShut row.2.1 row.2.2 → sendShut next.2.1 next.2.2

/-- A step from `row` to `next` keeps who holds the row, and opens no send side. -/
abbrev Keeps (next row : conn.Conn B E) : Prop := HolderKept (holder next) (holder row)

theorem HolderKept.refl (row : (Nat × U64 × Bool) × conn.State × conn.Fin) : HolderKept row row :=
  ⟨rfl, id⟩

theorem HolderKept.trans {last mid row : (Nat × U64 × Bool) × conn.State × conn.Fin}
    (late : HolderKept last mid) (early : HolderKept mid row) : HolderKept last row :=
  ⟨late.waiter.trans early.waiter, fun over => late.shut (early.shut over)⟩

theorem Keeps.of_eq {next row : conn.Conn B E} (same : next = row) : Keeps next row := by
  rw [same]
  exact .refl _

/-- A step that keeps the state and the FIN. -/
theorem Keeps.of_same {next row : conn.Conn B E} (waiter : waiter next = waiter row)
    (state : next.incarnation.state = row.incarnation.state)
    (fin : next.incarnation.send.fin = row.incarnation.send.fin) : Keeps next row :=
  ⟨waiter, fun over => by
    show sendShut next.incarnation.state next.incarnation.send.fin
    rw [state, fin]
    exact over⟩

/-- A step from a row whose send side is not over. -/
theorem Keeps.of_unshut {next row : conn.Conn B E} (waiter : waiter next = waiter row)
    (begins : ¬ SendShut row) : Keeps next row :=
  ⟨waiter, fun over => (begins over).elim⟩

/-- A step of a row that is not CLOSED to a state past LISTEN, with its FIN. -/
theorem Keeps.of_live {next row : conn.Conn B E} (waiter : waiter next = waiter row)
    (live : row.incarnation.state ≠ .Closed) (past : next.incarnation.state ≠ .Listen)
    (fin : next.incarnation.send.fin = row.incarnation.send.fin) : Keeps next row :=
  ⟨waiter, fun over => .inr ⟨past, fun none => ((over.resolve_left live).2 (fin.symm.trans none))⟩⟩

/-- `Keeps` of a row written out: its state and its FIN are as they were, or it is CLOSED, or the
state the step found says that the send side was not over, or still is. -/
macro "keeps_row" : tactic =>
  `(tactic| first
    | exact HolderKept.refl _
    | exact ⟨rfl, id⟩
    | exact ⟨rfl, fun _ => .inl rfl⟩
    | exact ⟨rfl, fun over => by
        dsimp only [TcpEffect.holder, TcpEffect.sendShut] at over ⊢
        simp_all⟩)

end TcpEffect
