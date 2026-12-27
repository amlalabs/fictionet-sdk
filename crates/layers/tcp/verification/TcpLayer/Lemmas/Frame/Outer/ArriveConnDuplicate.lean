import TcpLayer.Lemmas.Frame.Outer.Cold
import TcpLayer.Lemmas.Frame.Outer.Run
import TcpLayer.Lemmas.Frame.Outer.ArriveConnEpRoundCheck
import TcpLayer.Lemmas.Frame.Outer.ArriveConnSackRecovery
import TcpLayer.Lemmas.Frame.Outer.ConnConnEndLimitedCredit
import TcpLayer.Lemmas.Frame.Outer.ArriveConnAllowLimitedTransmit
import TcpLayer.Lemmas.Frame.Outer.ConnConnClearLimitedTransmit
import TcpLayer.Lemmas.Frame.Outer.ArriveConnInitRecoveryBudget
import TcpLayer.Lemmas.Frame.Outer.ArriveConnCapSuccessiveLoss
import TcpLayer.Lemmas.Frame.Outer.ConnConnRefreshColdMask

/-! # `arrive.Conn.duplicate` keeps the row's bound address and listener port

A successful run of `arrive.Conn.duplicate` leaves the row's `bound` and `listener_port` as they
were: only OPEN, the SYN-cookie seat and `reset_closed_in_place` write them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

theorem arrive_Conn_duplicate_out
    {B : Type}
    {E : Type}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E)
    (seg : arrive.Seg)
    (ece_block : Bool)
    (new_sack : Bool)
    {b : conn.Bound} {l : Option Std.U16} {m : Option Bool} {n : Std.U64} (h : Has b l m n self) :
    Out b l m n (arrive.Conn.duplicate coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg ece_block new_sack) id := by
  unfold arrive.Conn.duplicate
  outer_cold_run [arrive_Conn_ep_round_check_out, arrive_Conn_sack_recovery_out, conn_Conn_end_limited_credit_out, arrive_Conn_allow_limited_transmit_out, conn_Conn_clear_limited_transmit_out, arrive_Conn_init_recovery_budget_out, arrive_Conn_cap_successive_loss_out, conn_Conn_refresh_cold_mask_out]

end TcpLayerOuter
