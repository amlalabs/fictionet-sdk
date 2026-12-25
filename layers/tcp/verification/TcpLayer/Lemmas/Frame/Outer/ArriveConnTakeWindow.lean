import TcpLayer.Lemmas.Frame.Outer.Run
import TcpLayer.Lemmas.Frame.Outer.ArriveConnRecordWindow
import TcpLayer.Lemmas.Frame.Outer.AliveConnZwpAcked
import TcpLayer.Effect.Arrive.TakeWindow

/-! # `arrive.Conn.take_window` keeps the row's bound address and listener port

A successful run of `arrive.Conn.take_window` leaves the row's `bound` and `listener_port` as they
were: only OPEN, the SYN-cookie seat and `reset_closed_in_place` write them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

theorem arrive_Conn_take_window_out
    {B : Type}
    {E : Type}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E)
    (position : Std.U64)
    (una : Std.U64)
    (ack : Std.U64)
    (window : Std.U64)
    {b : conn.Bound} {l : Option Std.U16} {m : Option Bool} {n : Std.U64} (h : Has b l m n self) :
    Out b l m n (arrive.Conn.take_window coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self position una ack window) id := by
  refine ⟨fun out run => ?_⟩
  obtain ⟨window, wait⟩ := (TcpEffect.take_window_effect _ _ _ _ _ _ _ _ _ _).mp run
  obtain rfl := wait
  cases window with
  | matched update | shrunk_nonzero update =>
    have kept := (arrive_Conn_record_window_out _ _ _ _ _ _ _ _ h).run _ update
    exact ⟨kept.1, kept.2.1, kept.2.2.1, kept.2.2.2⟩
  | @shrunk_zero self1 _ _ update _ _ _ zwp =>
    have updated := (arrive_Conn_record_window_out _ _ _ _ _ _ _ _ h).run _ update
    have closed : Has b l m n (TcpEffect.takeWindowWithWindow self1 0#u64) := ⟨updated.1, updated.2.1, updated.2.2.1, updated.2.2.2⟩
    have kept := (alive_Conn_zwp_acked_out _ _ _ _ _ closed).run _ zwp
    exact ⟨kept.1, kept.2.1, kept.2.2.1, kept.2.2.2⟩

end TcpLayerOuter
