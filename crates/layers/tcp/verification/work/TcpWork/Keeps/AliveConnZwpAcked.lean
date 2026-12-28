import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.alive_Conn_half_open_user_timeout_deadline
import TcpWork.Keeps.AliveConnEndProbes
import TcpWork.Keeps.ConnConnRefreshColdMask
import FictionetLayerTcpCounted.alive_Conn_zwp_acked

/-! # What `alive.Conn.zwp_acked` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem alive.Conn.zwp_acked.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E)
    (out : conn.Conn B E) (c : Nat)
    (h : (alive.Conn.zwp_acked coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self).run = ok (out, c)) :
    Grows self out 0 0 0 := by
  have hbase : Base self := trivial
  unfold alive.Conn.zwp_acked at h
  explore_keep h

end fictionet_layer_tcp.Counted
