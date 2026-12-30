import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Alive.SetKeepAlive
import TcpLayer.Effect.RowKept.Alive.ArmIdle
import TcpLayer.Effect.RowKept.Alive.SettleIdle
import TcpLayer.Effect.RowKept.Alive.StartKeeping

/-! # `alive::Conn::set_keep_alive` keeps its row (`RowKept`)

A run of `alive.Conn.set_keep_alive` on the row `self` answers a row `r` with
`RowKept r self`, read through `set_keep_alive_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.alive.Conn.set_keep_alive»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {interval_ms : Std.U64}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.alive.Conn.set_keep_alive coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self interval_ms = ok r) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.set_keep_alive_effect

end TcpRowKept
