import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.output_Conn_skip_sacked

/-! # What `output.Conn.skip_sacked` keeps of the row's tables

It moves SND.NXT forward and nothing else. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.Conn.skip_sacked.keeps {B : Type _} {E : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))
    (self out : conn.Conn B E) (c : Nat)
    (h : (output.Conn.skip_sacked i1 i2 i3 i4 self).run = ok (out, c)) :
    Grows self out 0 0 0 := by
  have hbase : Base self := trivial
  unfold output.Conn.skip_sacked at h
  explore_keep h

end fictionet_layer_tcp.Counted
