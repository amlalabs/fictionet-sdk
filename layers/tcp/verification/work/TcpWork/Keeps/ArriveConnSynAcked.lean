import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.arrive_Conn_observe_rtt
import TcpWork.Keeps.ArriveConnSampleFromAck
import TcpWork.Keeps.ConnConnRefreshColdMask
import TcpWork.Keeps.ConnConnSetRetransmit
import TcpWork.Keeps.AliveConnArmIdle
import FictionetLayerTcpCounted.arrive_Conn_syn_acked

/-! # What `arrive.Conn.syn_acked` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem arrive.Conn.syn_acked.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (seg : arrive.Seg)
    (out : conn.Conn B E) (c : Nat)
    (h : (arrive.Conn.syn_acked coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg).run = ok (out, c)) :
    Grows self out 0 0 0 := by
  have hbase : Base self := trivial
  unfold arrive.Conn.syn_acked at h
  explore_keep h

end fictionet_layer_tcp.Counted
