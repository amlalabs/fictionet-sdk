import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Arrive.TextTaken
import TcpLayer.Effect.RowKept.Arrive.TextTakenDelayed

/-! # `arrive::Conn::text_taken` keeps its row (`RowKept`)

A run of `arrive.Conn.text_taken` on the row `self` answers a row `r` with
`RowKept r self`, read through `text_taken_eq` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.arrive.Conn.text_taken»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.text_taken coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self = ok r) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.text_taken_eq

end TcpRowKept
