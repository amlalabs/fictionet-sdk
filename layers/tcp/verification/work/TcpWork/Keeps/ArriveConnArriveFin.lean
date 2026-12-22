import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.conn_MSL_MS
import TcpWork.Keeps.ConnConnEnterTimeWait
import TcpWork.Keeps.AssembleRunsClear
import TcpWork.Keeps.ConnConnRefreshColdMask
import TcpWork.Keeps.AliveConnArmIdle
import FictionetLayerTcpCounted.arrive_Conn_arrive_fin

/-! # What `arrive.Conn.arrive_fin` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem arrive.Conn.arrive_fin.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E)
    (out : conn.Conn B E) (c : Nat)
    (h : (arrive.Conn.arrive_fin coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self).run = ok (out, c)) :
    Grows self out 0 0 0 := by
  have hbase : Base self := trivial
  unfold arrive.Conn.arrive_fin at h
  explore_keep h

end fictionet_layer_tcp.Counted
