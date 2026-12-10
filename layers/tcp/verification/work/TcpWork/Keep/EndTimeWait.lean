import FictionetLayerTcpCounted.conn_Conn_end_time_wait
import TcpWork.Keep.CloseRow

/-! # Ending TIME-WAIT

`conn.Conn.end_time_wait` closes the row. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type _} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem conn.Conn.end_time_wait.keep {self : conn.Conn B E}  {out : conn.Conn B E} {c : Nat}
    (h : (conn.Conn.end_time_wait i1 i2 i3 i4 self ).run = ok (out, c)) : Shrinks self out := by
  unfold conn.Conn.end_time_wait at h
  run_walk h
  keep_close h

end fictionet_layer_tcp.Counted
