import TcpLayer.Lemmas.Frame.Outer.Run
import TcpLayer.Effect.Arrive.ArriveText

/-! # `arrive.Conn.hold_fin` keeps the row's bound address and listener port

`hold_fin`'s scan rebuilds the row field by field; its three outcomes
(`hold_fin_cases`) each keep `bound` and `listener_port`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

theorem arrive_Conn_hold_fin_out {B E : Type}
    (iR : core.convert.AsRef B (Slice Std.U8)) (iM : core.convert.AsMut B (Slice Std.U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) («at» : Std.U64)
    {b : conn.Bound} {l : Option Std.U16} {m : Option Bool} {n : Std.U64} (h : Has b l m n self) :
    Out b l m n (arrive.Conn.hold_fin iR iM eR eM self «at») id := by
  refine ⟨fun c' run => ?_⟩
  rcases TcpLayerTier1.hold_fin_cases iR iM eR eM self c' «at» run with
    same | ⟨_, _, shape, -⟩ | ⟨_, _, -, shape, -⟩
  · rw [same]; exact h
  · rw [shape]; exact h
  · rw [shape]; exact h

end TcpLayerOuter
