import TcpLayer.Lemmas.Frame.Outer.Run
import TcpLayer.Lemmas.Frame.Outer.ArriveConnPassiveBackToListen
import TcpLayer.Lemmas.Frame.Outer.ConnConnOweChallengeAck
import TcpLayer.Lemmas.Frame.Outer.ArriveConnCrossingSynAckArrived

/-! # `arrive.Conn.arrive_open_syn` keeps the row's bound address and listener port

A successful run of `arrive.Conn.arrive_open_syn` leaves the row's `bound` and `listener_port` as they
were: only OPEN, the SYN-cookie seat and `reset_closed_in_place` write them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

theorem arrive_Conn_arrive_open_syn_out
    {B : Type}
    {E : Type}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E)
    (seg : arrive.Seg)
    {b : conn.Bound} {l : Option Std.U16} {m : Option Bool} {n : Std.U64} (h : Has b l m n self) :
    Out b l m n (arrive.Conn.arrive_open_syn coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg) id := by
  unfold arrive.Conn.arrive_open_syn
  outer_run [arrive_Conn_passive_back_to_listen_out, conn_Conn_owe_challenge_ack_out, arrive_Conn_crossing_syn_ack_arrived_out]

end TcpLayerOuter
