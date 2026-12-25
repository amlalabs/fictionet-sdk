import TcpLayer.Effect.Arrive.HoldForRto
import TcpLayer.Lemmas.Frame.Outer.Run
import TcpLayer.Lemmas.Frame.Outer.ConnConnSetRetransmit
import TcpLayer.Lemmas.Frame.Outer.ConnConnRefreshColdMask

/-! # `arrive.Conn.handle_ece` keeps the row's bound address and listener port

A successful run of `arrive.Conn.handle_ece` leaves the row's `bound` and `listener_port` as they
were: only OPEN, the SYN-cookie seat and `reset_closed_in_place` write them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

theorem arrive_Conn_handle_ece_out
    {B : Type}
    {E : Type}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E)
    {b : conn.Bound} {l : Option Std.U16} {m : Option Bool} {n : Std.U64} (h : Has b l m n self) :
    Out b l m n (arrive.Conn.handle_ece coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self) id := by
  unfold arrive.Conn.handle_ece
  simp only [TcpEffect.hold_for_rto_eq, bind_ok, uncurry_apply_pair]
  outer_run [conn_Conn_set_retransmit_out, conn_Conn_refresh_cold_mask_out]

end TcpLayerOuter
