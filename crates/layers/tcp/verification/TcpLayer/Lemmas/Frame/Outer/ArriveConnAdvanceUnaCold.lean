import TcpLayer.Effect.Arrive.AdvanceUnaCold
import TcpLayer.Lemmas.Frame.Outer.Run
import TcpLayer.Lemmas.Frame.Outer.ConnConnClearLimitedTransmit
import TcpLayer.Lemmas.Frame.Outer.ArriveConnSampleFromAck
import TcpLayer.Lemmas.Frame.Outer.ArriveConnEpRoundAck
import TcpLayer.Lemmas.Frame.Outer.ArriveConnRecoveryAcked
import TcpLayer.Lemmas.Frame.Outer.ArriveConnAdvanceUnaCubic
import TcpLayer.Lemmas.Frame.Outer.ArriveConnFinishFastRecovery
import TcpLayer.Lemmas.Frame.Outer.ConnConnRefreshColdMask

/-! # `arrive.Conn.advance_una_cold` keeps the row's bound address and listener port

A successful run of `arrive.Conn.advance_una_cold` leaves the row's `bound` and `listener_port` as they
were: only OPEN, the SYN-cookie seat and `reset_closed_in_place` write them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

private theorem note_cubic_limited_ack_out
    {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E} {acked : U64}
    {b : conn.Bound} {l : Option U16} {m : Option Bool} {n : U64}
    (h : Has b l m n self) :
    Out b l m n (arrive.Conn.note_cubic_limited_ack iR iM eR eM self acked) id := by
  rw [TcpEffect.note_cubic_limited_ack_eq]
  exact Out.of_ok h

theorem arrive_Conn_advance_una_cold_out
    {B : Type}
    {E : Type}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E)
    (una : Std.U64)
    (ack : Std.U64)
    (acked : Std.U64)
    (stamps : Option (Std.U32 × Std.U32))
    (ece_block : Bool)
    {b : conn.Bound} {l : Option Std.U16} {m : Option Bool} {n : Std.U64} (h : Has b l m n self) :
    Out b l m n (arrive.Conn.advance_una_cold coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self una ack acked stamps ece_block) id := by
  unfold arrive.Conn.advance_una_cold
  outer_run [note_cubic_limited_ack_out, conn_Conn_clear_limited_transmit_out, arrive_Conn_sample_from_ack_out, arrive_Conn_ep_round_ack_out, arrive_Conn_recovery_acked_out, arrive_Conn_advance_una_cubic_out, arrive_Conn_finish_fast_recovery_out, conn_Conn_refresh_cold_mask_out]

end TcpLayerOuter
