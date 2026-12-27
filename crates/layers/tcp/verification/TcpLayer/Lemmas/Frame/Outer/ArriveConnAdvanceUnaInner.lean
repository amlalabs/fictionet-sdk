import TcpLayer.Lemmas.Frame.Outer.Run
import TcpLayer.Lemmas.Frame.Outer.ArriveConnLeftHandshakeEdge
import TcpLayer.Lemmas.Frame.Outer.ArriveConnAdvanceUnaCold
import TcpLayer.Lemmas.Frame.Outer.ArriveConnSampleFromAck
import TcpLayer.Lemmas.Frame.Outer.ArriveConnRecoveryAck
import TcpLayer.Lemmas.Frame.Outer.ConnConnSetRetransmit

/-! # `arrive.Conn.advance_una_inner` keeps the row's bound address and listener port

A successful run of `arrive.Conn.advance_una_inner` leaves the row's `bound` and `listener_port` as they
were: only OPEN, the SYN-cookie seat and `reset_closed_in_place` write them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

theorem arrive_Conn_advance_una_inner_out
    {B : Type}
    {E : Type}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E)
    (ack : Std.U64)
    (stamps : Option (Std.U32 × Std.U32))
    (ece_block : Bool)
    {b : conn.Bound} {l : Option Std.U16} {m : Option Bool} {n : Std.U64} (h : Has b l m n self) :
    Out b l m n (arrive.Conn.advance_una_inner coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self ack stamps ece_block) id := by
  unfold arrive.Conn.advance_una_inner
  outer_run [arrive_Conn_left_handshake_edge_out, arrive_Conn_advance_una_cold_out, arrive_Conn_sample_from_ack_out, arrive_Conn_recovery_ack_out, conn_Conn_set_retransmit_out]

end TcpLayerOuter
