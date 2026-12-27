import TcpLayer.Effect.Arrive.TakeText
import TcpLayer.Lemmas.Frame.Outer.Run
import TcpLayer.Lemmas.Frame.Outer.ArriveConnHoldEarly
import TcpLayer.Lemmas.Frame.Outer.ArriveConnWriteUncovered
import TcpLayer.Lemmas.Frame.Outer.ArriveConnJoinEarlyHeld
import TcpLayer.Lemmas.Frame.Outer.ArriveConnTextTaken

/-! # `arrive.Conn.take_text` keeps the row's bound address and listener port

A successful run of `arrive.Conn.take_text` leaves the row's `bound` and `listener_port` as they
were: only OPEN, the SYN-cookie seat and `reset_closed_in_place` write them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

theorem arrive_Conn_take_text_out
    {B : Type}
    {E : Type}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E)
    (seg : arrive.Seg)
    (bytes : Slice Std.U8)
    (position : Std.U64)
    {b : conn.Bound} {l : Option Std.U16} {m : Option Bool} {n : Std.U64} (h : Has b l m n self) :
    Out b l m n (arrive.Conn.take_text coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg bytes position) Prod.snd := by
  refine ⟨fun ⟨_, out⟩ run => TcpEffect.take_text_keeps (K := fun x y => Has b l m n x → Has b l m n y)
    (fun first second => second ∘ first) (fun _ _ _ _ _ => id)
    (fun held kept => (arrive_Conn_hold_early_out _ _ _ _ _ _ _ _ _ kept).run _ held)
    (fun wrote kept => (arrive_Conn_write_uncovered_out _ _ _ _ _ _ _ kept).run _ wrote)
    (fun joined kept => (arrive_Conn_join_early_held_out _ _ _ _ _ kept).run _ joined)
    (fun acked kept => (arrive_Conn_text_taken_out _ _ _ _ _ kept).run _ acked) run h⟩

end TcpLayerOuter
