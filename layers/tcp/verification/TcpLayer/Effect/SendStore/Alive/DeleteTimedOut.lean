import TcpLayer.Effect.SendStore.Walk
import TcpLayer.Effect.Alive.IdleDue
import TcpLayer.Effect.SendStore.Alive.DiscardAndClose

/-! # `alive::Conn::delete_timed_out` keeps the send buffer's storage

A run of `alive.Conn.delete_timed_out` on the row `self` answers a row whose send buffer has the
storage of `self`'s, read through `delete_timed_out_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.alive.Conn.delete_timed_out»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {report : conn.CloseReport}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.alive.Conn.delete_timed_out coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self report = ok r) :
    r.send_buffer.storage = self.send_buffer.storage := by
  store_read _root_.TcpEffect.delete_timed_out_effect

end TcpSendStore
