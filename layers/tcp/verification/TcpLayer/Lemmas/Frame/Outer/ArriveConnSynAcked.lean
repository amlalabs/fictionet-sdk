import TcpLayer.Lemmas.Frame.Outer.Run
import TcpLayer.Lemmas.Frame.Outer.AliveConnArmIdle
import TcpLayer.Lemmas.Frame.Outer.ArriveConnSampleFromAck
import TcpLayer.Lemmas.Frame.Outer.ConnConnRefreshColdMask
import TcpLayer.Lemmas.Frame.Outer.ConnConnSetRetransmit

/-! # `arrive.Conn.syn_acked` keeps the row's bound address and listener port

A successful run of `arrive.Conn.syn_acked` leaves the row's `bound` and `listener_port` as they
were: only OPEN, the SYN-cookie seat and `reset_closed_in_place` write them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

theorem arrive_Conn_syn_acked_out
    {B : Type}
    {E : Type}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E)
    (seg : arrive.Seg)
    {b : conn.Bound} {l : Option Std.U16} {m : Option Bool} {n : Std.U64} (h : Has b l m n self) :
    Out b l m n (arrive.Conn.syn_acked coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg) id := by
  unfold arrive.Conn.syn_acked
  outer_run [alive_Conn_arm_idle_out, arrive_Conn_sample_from_ack_out, conn_Conn_refresh_cold_mask_out, conn_Conn_set_retransmit_out]

end TcpLayerOuter
