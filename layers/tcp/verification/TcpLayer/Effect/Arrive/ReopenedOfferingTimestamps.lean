import FictionetLayerTcp

/-! # `Conn::reopened_offering_timestamps`

Whether a TIME-WAIT row that took a segment was reopened by it (SYN-RECEIVED)
and offers Timestamps; the TIME-WAIT arm of `arrive_row_with` then seats the
connection's timestamp offset (`reopenStamp`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerReopenedOffering

variable {B E : Type}

/-- The value `reopened_offering_timestamps` answers. -/
def reopenedOffering (row : conn.Conn B E) : Bool :=
  (match row.incarnation.state with | .SynReceived => true | _ => false) &&
    row.settings.offer_timestamps

theorem reopened_offering_timestamps_eq
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    arrive.Conn.reopened_offering_timestamps bR bM eR eM row = ok (reopenedOffering row) := by
  unfold arrive.Conn.reopened_offering_timestamps reopenedOffering
  cases row.incarnation.state <;> simp

/-- A row outside SYN-RECEIVED was not reopened. -/
theorem reopenedOffering_of_ne {row : conn.Conn B E}
    (h : row.incarnation.state ≠ .SynReceived) : reopenedOffering row = false := by
  unfold reopenedOffering
  cases hs : row.incarnation.state <;> first | exact absurd hs h | rfl

/-- What the TIME-WAIT arm of `arrive_row_with` leaves of the row
`arrive_open_with` answered with: its timestamp offset seated when it was
reopened offering Timestamps, else the row as it is. -/
def reopenStamp (key : Std.Array U8 32#usize) (row : conn.Conn B E) : Result (conn.Conn B E) :=
  if reopenedOffering row then do
    let off ← ts_offset key row.incarnation.ends
    ok { row with incarnation.send_cold := { row.incarnation.send_cold with ts_offset := off } }
  else ok row

theorem reopenStamp_of_ne (key : Std.Array U8 32#usize) {row : conn.Conn B E}
    (h : row.incarnation.state ≠ .SynReceived) : reopenStamp key row = ok row := by
  unfold reopenStamp; rw [reopenedOffering_of_ne h]; rfl

end TcpLayerReopenedOffering
