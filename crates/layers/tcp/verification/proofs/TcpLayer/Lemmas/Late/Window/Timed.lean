import TcpLayer.Lemmas.Late.Rest.Kept
import TcpLayer.Lemmas.Late.Window.Started
import TcpLayer.Lemmas.Timers.WaitedStill

/-! # Text that waits has a time it waits from

`WindowWaits.now` reads it from the invariant. The one row left out has its persist timer still and owes the text.
`Timed` says of a row alone that it is not that one, as after `start_wait` (`Timed.of_waited`). -/

open Aeneas.Std fictionet_layer_tcp
open TcpLayerTopInv TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerLate

variable {M B E : Type} {row : conn.Conn B E}

/-- A row that owes text, with its persist timer still, no first segment put off and no probe gone or owed, has a
time for the text. -/
def Timed (row : conn.Conn B E) : Prop :=
  row.retrans.first_handoff = .None → row.retrans.probe_ms = 0#u64 → row.retrans.probe_owed = .No →
    row.timers.persist = seq.FAR → row.owes = true → TextWaitsFrom row row.now.val

/-- `start_wait` changes nothing on the row, so its timer runs already. -/
theorem Timed.of_waited (still : TcpEffect.waitedRow row = row) (rests : TextRests row) : Timed row :=
  fun first unprobed unowed _ _ =>
  have started := Started.of_waited row
  have due := (still ▸ started) first unprobed unowed rests.una.symm rests.acked rests.waits
  .inl ((due.trans (Nat.add_le_add_left (TcpEffect.persistMsOf_open rests.window _) _)).trans (le_max_right _ _))

/-- Text that waits now has waited since the row's time at the latest, or its persist timer stands still and the row
owes it, with no first segment put off. -/
theorem _root_.TcpLayerTopInv.WindowWaits.now {a : Agreed} {log : List (Entry M)} (window : WindowWaits row a log)
    (live : row.state ≠ .TimeWait) (waits : TextWaits a log) : TextWaitsFrom row row.now.val ∨
      (row.retrans.first_handoff = .None ∧ row.timers.persist = seq.FAR ∧ row.owes = true) := by
  cases handoff : row.retrans.first_handoff with
  | Deferred => exact .inl (window.put_off live waits handoff)
  | None =>
    exact (window.timed live ⟨⟨waits.1.1, waits.1.2.1⟩, waits.2.2⟩ handoff).symm.imp_right fun still =>
      ⟨rfl, still.1, still.2 waits⟩

end TcpLayerLate
