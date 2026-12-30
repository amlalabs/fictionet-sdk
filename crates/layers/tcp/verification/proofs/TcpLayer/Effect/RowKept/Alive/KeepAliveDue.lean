import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Alive.KeepAliveDue
import TcpLayer.Effect.RowKept.Alive.DeleteTimedOut
import TcpLayer.Effect.RowKept.Alive.OweKeepAlive
import TcpLayer.Effect.RowKept.User.QueueActiveReset

/-! # `alive::Conn::keep_alive_due` keeps its row (`RowKept`)

A run of `alive.Conn.keep_alive_due` on the row `self` answers a row `r` with
`RowKept r self`, read through `keep_alive_due_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.alive.Conn.keep_alive_due»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {now : Std.U64}
    {x0 : Bool}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.alive.Conn.keep_alive_due coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self now = ok (x0, r)) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.keep_alive_due_effect

end TcpRowKept
