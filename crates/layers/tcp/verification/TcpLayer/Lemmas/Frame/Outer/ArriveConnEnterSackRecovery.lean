import TcpLayer.Lemmas.Frame.Outer.Run
import TcpLayer.Lemmas.Frame.Outer.ArriveConnCountSackAck
import TcpLayer.Lemmas.Frame.Outer.ArriveConnCapSuccessiveLoss
import TcpLayer.Lemmas.Frame.Outer.ConnConnClearLimitedTransmit
import TcpLayer.Lemmas.Frame.Outer.ArriveConnInitRecoveryBudget
import TcpLayer.Lemmas.Frame.Outer.ConnConnRefreshColdMask

/-! # `arrive.Conn.enter_sack_recovery` keeps the row's bound address and listener port

A successful run of `arrive.Conn.enter_sack_recovery` leaves the row's `bound` and `listener_port` as they
were: only OPEN, the SYN-cookie seat and `reset_closed_in_place` write them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

theorem arrive_Conn_enter_sack_recovery_out
    {B : Type}
    {E : Type}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E)
    (ece_block : Bool)
    (advancing_ack : Bool)
    (new_sack : Bool)
    {b : conn.Bound} {l : Option Std.U16} {m : Option Bool} {n : Std.U64} (h : Has b l m n self) :
    Out b l m n (arrive.Conn.enter_sack_recovery coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self ece_block advancing_ack new_sack) id := by
  unfold arrive.Conn.enter_sack_recovery
  outer_run [arrive_Conn_count_sack_ack_out,
    arrive_Conn_cap_successive_loss_out, conn_Conn_clear_limited_transmit_out, arrive_Conn_init_recovery_budget_out, conn_Conn_refresh_cold_mask_out]

end TcpLayerOuter
