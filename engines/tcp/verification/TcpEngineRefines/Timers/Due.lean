import TcpEngineRefines.Trunk

/-! # A timer row falls due (RFC 9293 sections 3.8.1 and 3.10.8)

`due_spec`: `TcpConnection::due row` is the spec's `due now d` for the deadline `d`
the row stores. A stored deadline stops at `far`; below the horizon that
changes no answer (`stored_due`). `poll` asks it of each row in order.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- `TcpConnection::due row` is the spec's `due` of the deadline the row stores. -/
theorem due_spec (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) {t : TcpSpec.Tcb}
    (r : TcbRel s.tcb t) (clock : t.now < TcpSpec.horizon) (k : Usize) {d : Option TcpSpec.Tick}
    (hk : storedRow (row s.tcb k.val) d) :
    rules.TcpConnection.due W.asRef W.asMut W.clone W.services s k = ok (TcpSpec.due t.now d) := by
  obtain ⟨o, ho, hov⟩ := deadline_spec s.tcb k
  unfold storedRow at hk
  rw [← stored_due t.now clock d, ← hk, ← hov]
  unfold rules.TcpConnection.due
  rw [ho, bind_ok]
  cases o with
  | none => rfl
  | some x =>
    simp only [Option.map_some, TcpSpec.due, Option.any_some, ← r.now]
    congr 1

#print axioms due_spec

end TcpEngineRefines
