import FictionetLayerTcpCounted.conn_Conn_unblocked
import TcpWork.Calls.AliveConnPutOff

/-! # Work of `conn.Conn.unblocked`

At most 26 steps, 25 of them to take the mark (`alive.Conn.put_off.work`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type _} (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
  (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))

theorem conn.Conn.unblocked.work (self : conn.Conn B E) : Bounded (conn.Conn.unblocked i1 i2 i3 i4 self) 26 := by
  have mark := alive.Conn.put_off.work i1 i2 i3 i4
  unfold conn.Conn.unblocked
  generalize alive.Conn.put_off i1 i2 i3 i4 = put at mark ⊢
  bound_done

end fictionet_layer_tcp.Counted
