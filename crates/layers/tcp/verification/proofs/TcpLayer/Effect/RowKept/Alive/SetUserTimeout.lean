import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Alive.SetUserTimeout
import TcpLayer.Effect.RowKept.Alive.ArmIdle
import TcpLayer.Effect.RowKept.Alive.SettleIdle
import TcpLayer.Effect.RowKept.Alive.StartKeeping

/-! # `alive::Conn::set_user_timeout` keeps its row (`RowKept`)

A run of `alive.Conn.set_user_timeout` on the row `self` answers a row `r` with
`RowKept r self`, read through `set_user_timeout_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.alive.Conn.set_user_timeout»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {timeout_ms : Std.U64}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.alive.Conn.set_user_timeout coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self timeout_ms = ok r) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.set_user_timeout_effect

end TcpRowKept
