import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Arrive.SampleOwnClock
import TcpLayer.Effect.RowKept.Arrive.SampleKarn

/-! # `arrive::Conn::sample_own_clock` keeps its row (`RowKept`)

A run of `arrive.Conn.sample_own_clock` on the row `self` answers a row `r` with
`RowKept r self`, read through `sample_own_clock_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.arrive.Conn.sample_own_clock»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {una ack : Std.U64}
    {x0 : Std.U64}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.sample_own_clock coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self una ack = ok (x0, r)) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.sample_own_clock_effect

end TcpRowKept
