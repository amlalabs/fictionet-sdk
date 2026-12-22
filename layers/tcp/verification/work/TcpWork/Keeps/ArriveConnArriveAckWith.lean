import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.assemble_Runs_add
import TcpWork.Keeps.ConnConnInvalidAckPaced
import TcpWork.Keeps.ArriveConnAckOfSyn
import TcpWork.Keeps.ArriveConnAcceptAck
import FictionetLayerTcpCounted.arrive_Conn_arrive_ack_with

/-! # What `arrive.Conn.arrive_ack_with` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem arrive.Conn.arrive_ack_with.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (seg : arrive.Seg)
  (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
  (sack_len : Std.U8)
    (out : arrive.Step × (conn.Conn B E)) (c : Nat)
    (h : (arrive.Conn.arrive_ack_with coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg sack sack_len).run = ok (out, c)) :
    Grows self out.2 0 4 0 := by
  have hbase : Base self := trivial
  unfold arrive.Conn.arrive_ack_with at h
  explore_keep h

end fictionet_layer_tcp.Counted
