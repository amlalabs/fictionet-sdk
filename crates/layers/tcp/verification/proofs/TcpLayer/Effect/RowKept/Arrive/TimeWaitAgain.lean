import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Arrive.TimeWaitAgain
import TcpLayer.Effect.RowKept.Conn.EnterTimeWait

/-! # `arrive::Conn::time_wait_again` keeps its row (`RowKept`)

A run of `arrive.Conn.time_wait_again` on the row `self` answers a row `r` with
`RowKept r self`, read through `time_wait_again_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.arrive.Conn.time_wait_again»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {flags : Std.U8}
    {sequence : Std.U32}
    {text : Std.Usize}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.time_wait_again coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self flags sequence text = ok r) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.time_wait_again_effect

end TcpRowKept
