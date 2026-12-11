import TcpLayer.Effect.SendStore.Walk
import TcpLayer.Effect.Output.BackoffWaitingFirst
import TcpLayer.Effect.SendStore.Alive.ArmIdle
import TcpLayer.Effect.SendStore.Alive.OweKeepAlive

/-! # `output::Conn::backoff_waiting_first` keeps the send buffer's storage

A run of `output.Conn.backoff_waiting_first` on the row `self` answers a row whose send buffer has the
storage of `self`'s, read through `backoff_waiting_first_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.output.Conn.backoff_waiting_first»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {now : Std.U64}
    {syn : Bool}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.output.Conn.backoff_waiting_first coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self now syn = ok r) :
    r.send_buffer.storage = self.send_buffer.storage := by
  store_read _root_.TcpEffect.backoff_waiting_first_effect

end TcpSendStore
