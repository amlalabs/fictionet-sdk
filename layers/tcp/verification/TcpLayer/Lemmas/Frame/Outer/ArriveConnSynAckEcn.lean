import TcpLayer.Effect.Arrive.SynAckEcn
import TcpLayer.Lemmas.Frame.Outer.Run

/-! # `arrive.Conn.syn_ack_ecn` keeps the row's bound address and listener port

A successful run of `arrive.Conn.syn_ack_ecn` leaves the row's `bound` and `listener_port` as they
were: only OPEN, the SYN-cookie seat and `reset_closed_in_place` write them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

theorem arrive_Conn_syn_ack_ecn_out
    {B : Type}
    {E : Type}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E)
    (seg : arrive.Seg)
    {b : conn.Bound} {l : Option Std.U16} {m : Option Bool} {n : Std.U64} (h : Has b l m n self) :
    Out b l m n (arrive.Conn.syn_ack_ecn coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg) id := by
  refine ⟨fun out run => ?_⟩
  obtain ⟨ece, cwr, -, -, rfl⟩ := (TcpEffect.syn_ack_ecn_effect _ _ _ _ self seg out).mp run
  exact h

end TcpLayerOuter
