import TcpLayer.Effect.SendStore.Walk
import TcpLayer.Effect.User.OpenActiveOnDevice
import TcpLayer.Effect.SendStore.User.OpenActive
import TcpLayer.Effect.SendStore.User.OpenActiveWithMtu

/-! # `user::Conn::open_active_on_device` keeps the send buffer's storage

A run of `user.Conn.open_active_on_device` on the row `self` answers a row whose send buffer has the
storage of `self`'s, read through `open_active_on_device_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.user.Conn.open_active_on_device»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {ends : conn.Ends}
    {now : Std.U64}
    {generation : Std.U64}
    {mtu : Std.U32}
    {x0 : core.result.Result Unit user.CallError}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.user.Conn.open_active_on_device coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self ends now generation mtu = ok (x0, r)) :
    r.send_buffer.storage = self.send_buffer.storage := by
  store_read _root_.TcpEffect.open_active_on_device_effect

end TcpSendStore
