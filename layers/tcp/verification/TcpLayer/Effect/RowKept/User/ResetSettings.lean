import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.User.ResetSettings

/-! # `user::Conn::reset_settings` keeps its row (`RowKept`)

A run of `user.Conn.reset_settings` on the row `self` answers a row `r` with
`RowKept r self`, read through `reset_settings_eq` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.user.Conn.reset_settings»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.user.Conn.reset_settings coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self = ok r) :
    RowKept r self := by
  kept_read _root_.TcpEffect.reset_settings_eq

end TcpRowKept
