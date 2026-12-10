import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.conn_COLD_DEFERRED

/-! # `conn.Conn.refresh_cold_mask` keeps the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem conn.Conn.refresh_cold_mask.keeps {B E : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) (out : conn.Conn B E) (c : Nat)
    (h : (conn.Conn.refresh_cold_mask i1 i2 i3 i4 self).run = ok (out, c)) :
    Grows self out 0 0 0 := by
  have hbase : Base self := trivial
  unfold conn.Conn.refresh_cold_mask at h
  explore_keep h

end fictionet_layer_tcp.Counted
