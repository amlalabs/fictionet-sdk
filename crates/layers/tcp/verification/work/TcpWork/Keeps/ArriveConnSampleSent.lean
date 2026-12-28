import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.arrive_Conn_observe_rtt
import TcpWork.Keeps.ArriveConnObserveRtt
import FictionetLayerTcpCounted.arrive_Conn_sample_sent

/-! # What `arrive.Conn.sample_sent` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem arrive.Conn.sample_sent.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (sent_at : Std.U64)
    (out : Std.U64 × conn.Conn B E) (c : Nat)
    (h : (arrive.Conn.sample_sent coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self sent_at).run = ok (out, c)) :
    Grows self out.2 0 0 0 := by
  have hbase : Base self := trivial
  unfold arrive.Conn.sample_sent at h
  explore_keep h

end fictionet_layer_tcp.Counted
