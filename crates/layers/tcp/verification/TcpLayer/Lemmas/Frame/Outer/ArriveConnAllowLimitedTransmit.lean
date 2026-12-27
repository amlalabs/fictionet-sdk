import TcpLayer.Effect.Arrive.AllowLimitedTransmit
import TcpLayer.Lemmas.Frame.Outer.Run

/-! # `arrive.Conn.allow_limited_transmit` keeps the row's bound address and listener port

A successful run of `arrive.Conn.allow_limited_transmit` leaves the row's `bound` and `listener_port` as they
were: only OPEN, the SYN-cookie seat and `reset_closed_in_place` write them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

theorem arrive_Conn_allow_limited_transmit_out
    {B : Type}
    {E : Type}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) (ece_block : Bool)
    {b : conn.Bound} {l : Option Std.U16} {m : Option Bool} {n : Std.U64} (h : Has b l m n self) :
    Out b l m n (arrive.Conn.allow_limited_transmit coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self ece_block) id := by
  obtain ⟨_, _, row⟩ := TcpEffect.allowLimited_writes self ece_block
  rw [TcpEffect.allow_limited_transmit_eq, row]
  exact .of_ok h

end TcpLayerOuter
