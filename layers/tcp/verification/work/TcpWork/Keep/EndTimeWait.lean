import FictionetLayerTcpCounted.conn_Conn_end_time_wait
import TcpLayer.Effect.Conn.EndTimeWait
import TcpWork.Keep.CloseRow

/-! # Ending TIME-WAIT

`conn.Conn.end_time_wait` reports the close and closes the row
(`TcpEffect.end_time_wait_eq`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem shrinks_end_time_wait {self out : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.conn.Conn.end_time_wait i1 i2 i3 i4 self = ok out) :
    Shrinks self out := by
  rw [TcpEffect.end_time_wait_eq] at h
  exact (Shrinks.of_eq rfl rfl rfl rfl rfl rfl).trans (shrinks_close_row h)

theorem conn.Conn.end_time_wait.keep {self out : conn.Conn B E} {c : Nat}
    (h : (conn.Conn.end_time_wait i1 i2 i3 i4 self).run = ok (out, c)) : Shrinks self out :=
  shrinks_end_time_wait ((conn.Conn.end_time_wait.erase i1 i2 i3 i4 self out).mpr ⟨c, h⟩)

end fictionet_layer_tcp.Counted
