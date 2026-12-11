import TcpLayer.Effect.SendStore.Walk
import TcpLayer.Effect.Arrive.UpdateWindow
import TcpLayer.Effect.SendStore.Arrive.UpdateWindowScaled

/-! # `arrive::Conn::update_window` keeps the send buffer's storage

A run of `arrive.Conn.update_window` on the row `self` answers a row whose send buffer has the
storage of `self`'s, read through `update_window_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.arrive.Conn.update_window»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {position : Std.U64}
    {ack : Std.U64}
    {field : Std.U16}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.update_window coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self position ack field = ok r) :
    r.send_buffer.storage = self.send_buffer.storage := by
  store_read _root_.TcpEffect.update_window_effect

end TcpSendStore
