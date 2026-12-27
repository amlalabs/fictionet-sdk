import TcpLayer.Lemmas.Frame.Outer.Run
import TcpLayer.Lemmas.Frame.Outer.ConnConnRefreshColdMask
import TcpLayer.Effect.Arrive.AckOfSyn

/-! # `arrive.Conn.ack_of_syn` keeps the row's bound address and listener port

A successful run of `arrive.Conn.ack_of_syn` leaves the row's `bound` and `listener_port` as they
were: only OPEN, the SYN-cookie seat and `reset_closed_in_place` write them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

theorem arrive_Conn_ack_of_syn_out
    {B : Type}
    {E : Type}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E)
    (seg_seq : Std.U32)
    (offered : Std.U64)
    (ack : Std.U64)
    {b : conn.Bound} {l : Option Std.U16} {m : Option Bool} {n : Std.U64} (h : Has b l m n self) :
    Out b l m n (arrive.Conn.ack_of_syn coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg_seq offered ack) id := by
  refine ⟨fun r run => ?_⟩
  cases (TcpEffect.ack_of_syn_effect _ _ _ _ self seg_seq offered ack r).mp run with
  | established _ _ _ refresh | finWait1 _ _ _ refresh | other _ _ refresh =>
    exact (conn_Conn_refresh_cold_mask_out _ _ _ _ _ (by exact h)).run r refresh

end TcpLayerOuter
