import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.alive_Conn_forget_keep_alive
import TcpWork.Keeps.AliveConnArmIdle
import TcpWork.Keeps.AliveConnForgetKeepAlive
import FictionetLayerTcpCounted.alive_Conn_heard

/-! # What `alive.Conn.heard` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem alive.Conn.heard.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (now : Std.U64)
    (out : conn.Conn B E) (c : Nat)
    (h : (alive.Conn.heard coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self now).run = ok (out, c)) :
    Grows self out 0 0 0 := by
  have hbase : Base self := trivial
  unfold alive.Conn.heard at h
  explore_keep h

end fictionet_layer_tcp.Counted
