import TcpLayer.Effect.SendStore.Walk
import FictionetLayerTcp.Groups.output_Conn_backoff_waiting_first
import TcpLayer.Effect.SendStore.Alive.DiscardAndClose
import TcpLayer.Effect.SendStore.Alive.IdleDue
import TcpLayer.Effect.SendStore.Conn.EndTimeWait
import TcpLayer.Effect.SendStore.Conn.RefreshColdMask
import TcpLayer.Effect.SendStore.Output.RetransmitTimeout

/-! # `output::Conn::tick` keeps the send buffer's storage

A run of `output.Conn.tick` on the row `self` answers a row whose send buffer has the
storage of `self`'s (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.output.Conn.tick»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {now : Std.U64}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.output.Conn.tick coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self now = ok r) :
    r.send_buffer.storage = self.send_buffer.storage := by
  unfold _root_.fictionet_layer_tcp.output.Conn.tick at h
  store_walk

end TcpSendStore
