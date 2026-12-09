import FictionetLayerTcp.Groups.output_Conn_fin_unsent

/-! # `Conn::fin_unsent`, the one place proofs read it

`fin_unsent` answers whether this end's FIN is still to go: queued by CLOSE,
or sent with SND.NXT at or below it (pulled back by a retransmission
timeout).

`finUnsent` is that answer as a function of the row, and `fin_unsent_eq`
states the run. This is the only file that unfolds `output.Conn.fin_unsent`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- This end's FIN is still to go: queued, or sent at `at` with SND.NXT at or
below `at`. -/
def finUnsent {B E : Type} (row : conn.Conn B E) : Bool :=
  match row.incarnation.send.fin with
  | .None => false
  | .Queued => true
  | .Sent at_ => decide (row.incarnation.send.next ≤ at_)

/-- The effect lemma of `fin_unsent`, the only proof that unfolds it. -/
theorem fin_unsent_eq {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    output.Conn.fin_unsent bR bM eR eM row = ok (finUnsent row) := by
  unfold output.Conn.fin_unsent finUnsent
  cases row.incarnation.send.fin <;> rfl

/-- No FIN: nothing of it is still to go. -/
theorem finUnsent_none {B E : Type} (row : conn.Conn B E)
    (none : row.incarnation.send.fin = .None) : finUnsent row = false := by
  unfold finUnsent
  rw [none]

/-- A queued FIN is still to go. -/
theorem finUnsent_queued {B E : Type} (row : conn.Conn B E)
    (queued : row.incarnation.send.fin = .Queued) : finUnsent row = true := by
  unfold finUnsent
  rw [queued]

/-- A FIN still to go was queued or sent. -/
theorem fin_ne_none_of_finUnsent {B E : Type} (row : conn.Conn B E)
    (unsent : finUnsent row = true) : row.incarnation.send.fin ≠ .None := by
  intro none
  rw [finUnsent_none row none] at unsent
  cases unsent

end TcpEffect
