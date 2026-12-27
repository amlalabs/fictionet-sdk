import TcpLayer.Inv.TopInv.RowDefs.WindowWaits

/-! # The time from which the text of a row waits

`TextFrom row since`: the row counts the wait of its text from `since` at the latest, and SND.UNA has stood since then.
The octets of the millisecond in which SND.UNA moved may hold a segment back (RFC 7323 5.4). So a time before that
move is not the start of the wait. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerLate

variable {B E : Type} {old row : conn.Conn B E} {since : Nat}

structure TextFrom (row : conn.Conn B E) (since : Nat) : Prop where
  una_since : row.retrans.una_since.val ≤ since
  waits : TextWaitsFrom row since

theorem TextFrom.later {later : Nat} (from_ : TextFrom row since) (le : since ≤ later) : TextFrom row later :=
  ⟨from_.una_since.trans le, from_.waits.later le⟩

theorem TextFrom.of_frame (from_ : TextFrom old since) (ready : RowReadyOrDeferred old → RowReadyOrDeferred row)
    (now : old.now.val ≤ row.now.val := by exact le_rfl)
    (hold : row.ecn.timer_hold = old.ecn.timer_hold := by rfl)
    (retransmit : old.timers.retransmit.val ≤ row.timers.retransmit.val := by exact le_rfl)
    (persist : row.timers.persist.val ≤ old.timers.persist.val := by exact le_rfl)
    (first : row.retrans.first_handoff = old.retrans.first_handoff := by rfl)
    (retry : row.retrans.retry_since = old.retrans.retry_since := by rfl)
    (una_since : row.retrans.una_since = old.retrans.una_since := by rfl) : TextFrom row since :=
  ⟨una_since ▸ from_.una_since, from_.waits.of_frame ready now hold retransmit persist first retry⟩

end TcpLayerLate
