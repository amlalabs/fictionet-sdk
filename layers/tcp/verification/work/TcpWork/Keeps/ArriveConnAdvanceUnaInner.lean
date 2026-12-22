import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.congestion_icbrt_loop
import TcpWork.Keeps.FlightFlightAcknowledge
import TcpWork.Keeps.ArriveConnLeftHandshakeEdge
import TcpWork.Keeps.ArriveConnAdvanceUnaCold
import TcpWork.Keeps.ArriveConnSampleFromAck
import TcpWork.Keeps.ArriveConnRecoveryAck
import TcpWork.Keeps.ConnConnSetRetransmit
import FictionetLayerTcpCounted.arrive_Conn_advance_una_inner

/-! # What `arrive.Conn.advance_una_inner` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem arrive.Conn.advance_una_inner.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (ack : Std.U64)
  (stamps : Option (Std.U32 × Std.U32)) (ece_block : Bool)
    (out : conn.Conn B E) (c : Nat)
    (h : (arrive.Conn.advance_una_inner coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self ack stamps ece_block).run = ok (out, c)) :
    Grows self out 0 0 0 := by
  have hbase : Base self := trivial
  unfold arrive.Conn.advance_una_inner at h
  explore_keep h

end fictionet_layer_tcp.Counted
