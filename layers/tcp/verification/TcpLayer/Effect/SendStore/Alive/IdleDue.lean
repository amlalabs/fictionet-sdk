import TcpLayer.Effect.SendStore.Walk
import FictionetLayerTcp.Groups.alive_Conn_owe_keep_alive
import TcpLayer.Effect.SendStore.Alive.ArmIdle
import TcpLayer.Effect.SendStore.Alive.DeleteTimedOut
import TcpLayer.Effect.SendStore.Alive.KeepAliveDue

/-! # `alive::Conn::idle_due` keeps the send buffer's storage

A run of `alive.Conn.idle_due` on the row `self` answers a row whose send buffer has the
storage of `self`'s (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.alive.Conn.idle_due»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {now : Std.U64}
    {x0 : Bool}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.alive.Conn.idle_due coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self now = ok (x0, r)) :
    r.send_buffer.storage = self.send_buffer.storage := by
  unfold _root_.fictionet_layer_tcp.alive.Conn.idle_due at h
  store_walk

end TcpSendStore
