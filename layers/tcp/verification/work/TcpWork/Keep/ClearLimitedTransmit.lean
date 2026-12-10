import FictionetLayerTcpCounted.conn_Conn_clear_limited_transmit
import TcpWork.Keep.Shrinks

/-! # Clearing limited transmit

`conn.Conn.clear_limited_transmit` clears the limited-transmit marks and
nothing a plan reads. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type _} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem conn.Conn.clear_limited_transmit.keep {self out : conn.Conn B E} {c : Nat}
    (h : (conn.Conn.clear_limited_transmit i1 i2 i3 i4 self).run = ok (out, c)) :
    Shrinks self out := by
  unfold conn.Conn.clear_limited_transmit at h
  keep_walk
  all_goals subst_vars
  keep_close

end fictionet_layer_tcp.Counted
