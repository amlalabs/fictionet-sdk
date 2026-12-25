import FictionetLayerTcp.Groups.conn_Conn_unblocked
import TcpLayer.Effect.Alive.PutOff

/-! # `Conn::unblocked`, the one place proofs read it

The layer below may now take what it deferred of this row: the row owes it again. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}

/-- Move a deferred row into the ordinary output queue. -/
def clearDeferredRow (row : conn.Conn B E) : conn.Conn B E :=
  if (row.incarnation.cold_mask &&& conn.COLD_DEFERRED) != 0#u8 then
    { putOff false row with owes := true }
  else row

theorem unblocked_eq (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) : conn.Conn.unblocked bR bM eR eM row = ok (clearDeferredRow row) := by
  unfold conn.Conn.unblocked clearDeferredRow
  split <;> simp_all [lift, put_off_eq]

/-- Only `owes` and what `put_off` writes change. -/
theorem clearDeferredRow_frame (row : conn.Conn B E) :
    ∃ owes parts, clearDeferredRow row = { withMark row parts with owes } := by
  unfold clearDeferredRow
  split
  · exact ⟨_, _, rfl⟩
  · exact ⟨row.owes, ⟨row.incarnation.cold_mask, row.incarnation.keep_alive_at, row.incarnation.user_timeout_at,
      row.incarnation.timers.idle, row.incarnation.timers.wake⟩, rfl⟩

end TcpEffect
