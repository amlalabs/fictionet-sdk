import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.output_Conn_start_wait

/-! # What `output.Conn.start_wait` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.Conn.start_wait.keeps {B : Type _} {E : Type _} (i1 : core.convert.AsRef B (Slice Std.U8))
    (i2 : core.convert.AsMut B (Slice Std.U8)) (i3 : core.convert.AsRef E (Slice assemble.Run))
    (i4 : core.convert.AsMut E (Slice assemble.Run)) (self out : conn.Conn B E) (c : Nat)
    (h : (output.Conn.start_wait i1 i2 i3 i4 self).run = ok (out, c)) : Grows self out 0 0 0 := by
  have hbase : Base self := trivial
  unfold output.Conn.start_wait output.Conn.wait_from at h
  explore_keep h

end fictionet_layer_tcp.Counted
