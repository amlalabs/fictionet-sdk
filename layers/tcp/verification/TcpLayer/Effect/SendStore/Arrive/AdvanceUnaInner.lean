import TcpLayer.Effect.SendStore.Walk
import TcpLayer.Effect.Arrive.AdvanceUnaInner
import TcpLayer.Effect.SendStore.Arrive.AdvanceUnaCold
import TcpLayer.Effect.SendStore.Arrive.LeftHandshakeEdge
import TcpLayer.Effect.SendStore.Arrive.RecoveryAck
import TcpLayer.Effect.SendStore.Arrive.SampleFromAck
import TcpLayer.Effect.SendStore.Conn.SetRetransmit
import TcpLayer.Effect.SendStore.Ring.Clear
import TcpLayer.Effect.SendStore.Ring.Consume

/-! # `arrive::Conn::advance_una_inner` keeps the send buffer's storage

A run of `arrive.Conn.advance_una_inner` on the row `self` answers a row whose send buffer has the
storage of `self`'s, read through `advance_una_inner_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.arrive.Conn.advance_una_inner»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {ack : Std.U64}
    {stamps : Option (Std.U32 × Std.U32)}
    {ece_block : Bool}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.advance_una_inner coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self ack stamps ece_block = ok r) :
    r.send_buffer.storage = self.send_buffer.storage := by
  store_read _root_.TcpEffect.advance_una_inner_effect

end TcpSendStore
