import TcpLayer.Lemmas.Frame.Outer.Run
import TcpLayer.Lemmas.Frame.Outer.AliveConnArmIdle
import TcpLayer.Lemmas.Frame.Outer.ArriveConnEcnOff
import TcpLayer.Lemmas.Frame.Outer.ConnConnInvalidAckPaced
import TcpLayer.Lemmas.Frame.Outer.ConnConnRefreshColdMask

/-! # `arrive.Conn.retry_passive_syn` keeps the row's bound address and listener port

A successful run of `arrive.Conn.retry_passive_syn` leaves the row's `bound` and `listener_port` as they
were: only OPEN, the SYN-cookie seat and `reset_closed_in_place` write them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

theorem arrive_Conn_retry_passive_syn_out
    {B : Type}
    {E : Type}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E)
    (seg : arrive.Seg)
    (lifted_seq : Std.U64)
    (paws : Bool)
    (unsent : Bool)
    {b : conn.Bound} {l : Option Std.U16} {m : Option Bool} {n : Std.U64} (h : Has b l m n self) :
    Out b l m n (arrive.Conn.retry_passive_syn coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg lifted_seq paws unsent) Prod.snd := by
  unfold arrive.Conn.retry_passive_syn
  outer_run [arrive_Conn_ecn_off_out, conn_Conn_refresh_cold_mask_out, alive_Conn_arm_idle_out,
    conn_Conn_invalid_ack_paced_out]

end TcpLayerOuter
