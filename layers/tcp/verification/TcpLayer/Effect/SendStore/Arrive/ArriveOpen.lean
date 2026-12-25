import TcpLayer.Effect.SendStore.Walk
import TcpLayer.Effect.Arrive.ArriveOpen
import TcpLayer.Effect.SendStore.Arrive.AdvanceUna
import TcpLayer.Effect.SendStore.Arrive.ArriveOpenGeneral
import TcpLayer.Effect.SendStore.Arrive.Reset
import TcpLayer.Effect.SendStore.Arrive.TakeWindow
import TcpLayer.Effect.SendStore.Arrive.TextTaken
import TcpLayer.Effect.SendStore.Arrive.UpdateWindow
import TcpLayer.Effect.SendStore.Output.StartWait

/-! # `arrive::Conn::arrive_open` keeps the send buffer's storage

A run of `arrive.Conn.arrive_open` on the row `self` answers a row whose send buffer has the
storage of `self`'s, read through `arrive_open_eq` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.arrive.Conn.arrive_open»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {seg : arrive.Seg}
    {bytes : Slice Std.U8}
    {x0 : arrive.Reply}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.arrive_open coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg bytes = ok (x0, r)) :
    r.send_buffer.storage = self.send_buffer.storage := by
  store_read _root_.TcpEffect.arrive_open_eq

end TcpSendStore
