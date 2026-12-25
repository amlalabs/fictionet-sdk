import TcpLayer.Effect.Arrive.EceHoldStart
import TcpLayer.Effect.Arrive.ResendIntoClosed
import TcpLayer.Lemmas.Frame.Outer.Run
import TcpLayer.Lemmas.Frame.Outer.ArriveConnIngestSackBlocks
import TcpLayer.Lemmas.Frame.Outer.ArriveConnHandleEce
import TcpLayer.Lemmas.Frame.Outer.ArriveConnAdvanceUnaInner
import TcpLayer.Lemmas.Frame.Outer.ArriveConnDuplicate
import TcpLayer.Lemmas.Frame.Outer.ArriveConnEnterSackRecovery
import TcpLayer.Lemmas.Frame.Outer.ArriveConnTakeWindow
import TcpLayer.Lemmas.Frame.Outer.AliveConnZwpAcked
import TcpLayer.Lemmas.Frame.Outer.AliveConnArmIdle
import TcpLayer.Lemmas.Frame.Outer.ArriveConnAfterAck

/-! # `arrive.Conn.accept_ack` keeps the row's bound address and listener port

A successful run of `arrive.Conn.accept_ack` leaves the row's `bound` and `listener_port` as they
were: only OPEN, the SYN-cookie seat and `reset_closed_in_place` write them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

theorem arrive_Conn_accept_ack_out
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
    (ack : Std.U64)
    {b : conn.Bound} {l : Option Std.U16} {m : Option Bool} {n : Std.U64} (h : Has b l m n self) :
    Out b l m n (arrive.Conn.accept_ack coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg sack sack_len ack) Prod.snd := by
  unfold arrive.Conn.accept_ack
  simp only [TcpEffect.start_ece_hold_eq, TcpEffect.resend_into_closed_eq]
  outer_run [arrive_Conn_ingest_sack_blocks_out, arrive_Conn_handle_ece_out, arrive_Conn_advance_una_inner_out, arrive_Conn_duplicate_out, arrive_Conn_enter_sack_recovery_out, arrive_Conn_take_window_out, alive_Conn_zwp_acked_out, alive_Conn_arm_idle_out, arrive_Conn_after_ack_out]
  -- the start of the ECN-Echo hold writes only the timers, the resend into a closed window only `resend`
  all_goals
    rename_i _ kept
    exact kept

end TcpLayerOuter
