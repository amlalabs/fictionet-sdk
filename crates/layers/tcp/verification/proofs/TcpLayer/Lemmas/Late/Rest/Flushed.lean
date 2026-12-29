import TcpLayer.Effect.Tcp.FlushRowReset
import TcpLayer.Lemmas.Late.Rest.Arrive

/-! # A row gives the reset it owes to the host

The row then owes no reset, and nothing at all when it is CLOSED. No text of it waits from another time. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerFlushRowReset

set_option autoImplicit false

namespace TcpLayerLate

variable {B E : Type} {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {law : PoolProofs.Lawful eR eM} {row : conn.Conn B E}

private theorem SameSend.of_flushed (open_ : row.incarnation.state ≠ .Closed) : SameSend row (flushed row) := by
  have open_ : TcpLayerTickRowForTake.stateClosed row.incarnation.state = false := by
    revert open_; cases row.incarnation.state <;> simp [TcpLayerTickRowForTake.stateClosed]
  rw [flushed, open_]
  exact { kept := fun _ waits => waits.of_frame id }

theorem Resting.of_flushed (row : conn.Conn B E) : Resting row (flushed row) := by
  by_cases opened : TcpEffect.Opened row.incarnation.state
  · exact (SameSend.of_flushed fun is => by simp [is, TcpEffect.Opened] at opened).resting
  · exact .of_not opened

theorem Readied.of_flushed (row : conn.Conn B E) : Readied law row (flushed row) := by
  by_cases closed : row.incarnation.state = .Closed
  · exact .of_not (fun stands => stands.not_opening.1 closed) id
  · exact .of_same rfl rfl rfl rfl fun _ => (SameSend.of_flushed closed).kept

end TcpLayerLate
