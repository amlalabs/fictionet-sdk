import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.User.SetNagle
import TcpLayer.Effect.RowKept.User.ReleaseNagle

/-! # `user::Conn::set_nagle` keeps its row (`RowKept`)

A run of `user.Conn.set_nagle` on the row `self` answers a row `r` with
`RowKept r self`, read through `set_nagle_eq` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.user.Conn.set_nagle»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {enabled : Bool}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.user.Conn.set_nagle coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self enabled = ok r) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.set_nagle_eq

end TcpRowKept
