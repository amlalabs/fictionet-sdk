import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.assemble_Runs_add
import TcpWork.Keeps.ArriveConnIngestSackBlocks
import TcpWork.Keeps.ArriveConnHandleEce
import TcpWork.Keeps.ArriveConnAdvanceUnaInner
import TcpWork.Keeps.ArriveConnDuplicate
import TcpWork.Keeps.ArriveConnEnterSackRecovery
import TcpWork.Keeps.ArriveConnTakeWindow
import TcpWork.Keeps.ArriveConnResendIntoClosed
import TcpWork.Keeps.AliveConnZwpAcked
import TcpWork.Keeps.AliveConnArmIdle
import TcpWork.Keeps.ArriveConnAfterAck
import FictionetLayerTcpCounted.arrive_Conn_accept_ack

/-! # What `arrive.Conn.accept_ack` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem arrive.Conn.accept_ack.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (seg : arrive.Seg)
  (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
  (sack_len : Std.U8) (ack : Std.U64)
    (out : arrive.Step × (conn.Conn B E)) (c : Nat)
    (h : (arrive.Conn.accept_ack coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg sack sack_len ack).run = ok (out, c)) :
    Grows self out.2 0 4 0 := by
  have hbase : Base self := trivial
  unfold arrive.Conn.accept_ack at h
  explore_keep h

end fictionet_layer_tcp.Counted
