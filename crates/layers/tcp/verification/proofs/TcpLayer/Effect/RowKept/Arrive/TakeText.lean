import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Arrive.TakeText
import TcpLayer.Effect.RowKept.Arrive.HoldEarly
import TcpLayer.Effect.RowKept.Arrive.JoinEarlyHeld
import TcpLayer.Effect.RowKept.Arrive.TextTaken
import TcpLayer.Effect.RowKept.Arrive.WriteUncovered
import TcpLayer.Effect.RowKept.Ring.Extend

/-! # `arrive::Conn::take_text` keeps its row (`RowKept`)

A run of `arrive.Conn.take_text` on the row `self` answers a row `r` with
`RowKept r self`, through `take_text_keeps`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.arrive.Conn.take_text»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {seg : arrive.Seg}
    {bytes : Slice Std.U8}
    {position : Std.U64}
    {x0 : Bool}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.take_text coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg bytes position = ok (x0, r)) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  exact _root_.TcpEffect.take_text_keeps
    (K := fun x y => RowKept coreconvertAsMutESliceRunInst seat y x)
    (fun first second => second.trans first) (fun _ _ _ _ _ => .same rfl rfl rfl)
    «fictionet_layer_tcp.arrive.Conn.hold_early» «fictionet_layer_tcp.arrive.Conn.write_uncovered»
    «fictionet_layer_tcp.arrive.Conn.join_early_held» «fictionet_layer_tcp.arrive.Conn.text_taken» h

end TcpRowKept
