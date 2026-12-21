import TcpLayer.Effect.SendStore.Walk
import TcpLayer.Effect.Arrive.Sample
import TcpLayer.Effect.SendStore.Arrive.ObserveRtt

/-! # `arrive::Conn::sample` keeps the send buffer's storage

A run of `arrive.Conn.sample` on the row `self` answers a row whose send buffer has the
storage of `self`'s, read through `sample_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.arrive.Conn.sample»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {echo : Std.U32}
    {x0 : Std.U64}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.sample coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self echo = ok (x0, r)) :
    r.send_buffer.storage = self.send_buffer.storage := by
  store_read _root_.TcpEffect.sample_effect

end TcpSendStore
