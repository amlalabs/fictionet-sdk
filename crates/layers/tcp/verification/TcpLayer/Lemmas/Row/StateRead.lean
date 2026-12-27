import Library
import FictionetLayerTcp

/-! # How the translation reads a row's state

Aeneas writes `matches!(self.incarnation.state, State::SynReceived)` as a
match that answers the state and the flag, and then rewrites the row with
the state it read. These lemmas turn both back into the row and
`synReceived`, for the effect files of the functions that read the state
this way (`Conn::reset`, `Conn::arrive_open_syn`): `state_read` and
`state_read_inv` for the first, `flag_of` for the second.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerStateRead

variable {B E : Type}

/-- Whether a state is SYN-RECEIVED. -/
def synReceived (st : conn.State) : Bool :=
  match st with
  | .SynReceived => true
  | _ => false

/-- The translation rewrites the row with the state it read. -/
theorem with_state {row : conn.Conn B E} {st : conn.State}
    (h : row.incarnation.state = st) :
    ({ row with incarnation := { row.incarnation with state := st } } : conn.Conn B E) = row := by
  rw [← h]

/-- The translation's read of the state: the state and whether it is
SYN-RECEIVED. Readers apply it to the translation's own match by
`Library.bind_eq_ok.mpr ⟨_, `, and⟩ `Eq.trans`, which compare the two
matches by their values. -/
theorem state_read (row : conn.Conn B E) :
    (match row.incarnation.state with
      | conn.State.Closed => ok (conn.State.Closed, false)
      | conn.State.Listen => ok (conn.State.Listen, false)
      | conn.State.SynSent => ok (conn.State.SynSent, false)
      | conn.State.SynReceived => ok (conn.State.SynReceived, true)
      | conn.State.Established => ok (conn.State.Established, false)
      | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
      | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
      | conn.State.CloseWait => ok (conn.State.CloseWait, false)
      | conn.State.Closing => ok (conn.State.Closing, false)
      | conn.State.LastAck => ok (conn.State.LastAck, false)
      | conn.State.TimeWait => ok (conn.State.TimeWait, false) : Result (conn.State × Bool)) =
      ok (row.incarnation.state, synReceived row.incarnation.state) := by
  cases row.incarnation.state <;> rfl

/-- What the translation's read of the state answered. -/
theorem state_read_inv {row : conn.Conn B E} {s : conn.State} {b : Bool}
    (h : (ok (row.incarnation.state, synReceived row.incarnation.state) : Result (conn.State × Bool)) =
      ok (s, b)) :
    s = row.incarnation.state ∧ b = synReceived row.incarnation.state := by
  have e := Prod.mk.inj (Result.ok_injective h)
  exact ⟨e.1.symm, e.2.symm⟩

/-- The translation's second read of the state. -/
theorem flag_of (st : conn.State) :
    (match st with
      | conn.State.Closed => ok false
      | conn.State.Listen => ok false
      | conn.State.SynSent => ok false
      | conn.State.SynReceived => ok true
      | conn.State.Established => ok false
      | conn.State.FinWait1 => ok false
      | conn.State.FinWait2 => ok false
      | conn.State.CloseWait => ok false
      | conn.State.Closing => ok false
      | conn.State.LastAck => ok false
      | conn.State.TimeWait => ok false : Result Bool) = ok (synReceived st) := by
  cases st <;> simp only [synReceived]

theorem synReceived_of {st : conn.State} (h : synReceived st = true) : st = .SynReceived := by
  revert h
  cases st <;> simp [synReceived]

end TcpLayerStateRead
