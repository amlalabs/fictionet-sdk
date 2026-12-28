import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.arrive_Conn_observe_rtt
import TcpWork.Keeps.ArriveConnSampleOwnClock
import TcpWork.Keeps.ArriveConnSample
import FictionetLayerTcpCounted.arrive_Conn_sample_from_ack

/-! # What `arrive.Conn.sample_from_ack` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem arrive.Conn.sample_from_ack.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (stamps : Option (Std.U32 × Std.U32))
  (una ack : Std.U64)
    (out : conn.Conn B E) (c : Nat)
    (h : (arrive.Conn.sample_from_ack coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self stamps una ack).run = ok (out, c)) :
    Grows self out 0 0 0 := by
  have hbase : Base self := trivial
  unfold arrive.Conn.sample_from_ack at h
  explore_keep h

end fictionet_layer_tcp.Counted
