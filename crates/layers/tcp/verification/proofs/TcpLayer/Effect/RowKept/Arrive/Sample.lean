import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Arrive.Sample
import TcpLayer.Effect.RowKept.Arrive.ObserveRtt

/-! # `arrive::Conn::sample` keeps its row (`RowKept`)

A run of `arrive.Conn.sample` on the row `self` answers a row `r` with
`RowKept r self`, read through `sample_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.arrive.Conn.sample»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {echo : Std.U32}
    {x0 : Std.U64}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.sample coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self echo = ok (x0, r)) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.sample_effect

end TcpRowKept
