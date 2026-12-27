import TcpLayer.Lemmas.Frame.Outer.Run
import TcpLayer.Lemmas.Frame.Outer.ConnConnInvalidAckPaced
import TcpLayer.Lemmas.Frame.Outer.ArriveConnAckOfSyn
import TcpLayer.Lemmas.Frame.Outer.ArriveConnAcceptAck

/-! # `arrive.Conn.arrive_ack_with` keeps the row's bound address and listener port

A successful run of `arrive.Conn.arrive_ack_with` leaves the row's `bound` and `listener_port` as they
were: only OPEN, the SYN-cookie seat and `reset_closed_in_place` write them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

theorem arrive_Conn_arrive_ack_with_out
    {B : Type}
    {E : Type}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E)
    (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (sack_len : Std.U8)
    {b : conn.Bound} {l : Option Std.U16} {m : Option Bool} {n : Std.U64} (h : Has b l m n self) :
    Out b l m n (arrive.Conn.arrive_ack_with coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg sack sack_len) Prod.snd := by
  unfold arrive.Conn.arrive_ack_with
  outer_run [conn_Conn_invalid_ack_paced_out, arrive_Conn_ack_of_syn_out, arrive_Conn_accept_ack_out]

end TcpLayerOuter
