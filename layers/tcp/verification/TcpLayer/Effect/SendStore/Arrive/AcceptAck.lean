import TcpLayer.Effect.SendStore.Walk
import FictionetLayerTcp.Groups.assemble_Runs_add
import TcpLayer.Effect.SendStore.Alive.ArmIdle
import TcpLayer.Effect.SendStore.Alive.ZwpAcked
import TcpLayer.Effect.SendStore.Arrive.AdvanceUnaInner
import TcpLayer.Effect.SendStore.Arrive.AfterAck
import TcpLayer.Effect.SendStore.Arrive.Duplicate
import TcpLayer.Effect.SendStore.Arrive.EnterSackRecovery
import TcpLayer.Effect.SendStore.Arrive.HandleEce
import TcpLayer.Effect.SendStore.Arrive.IngestSackBlocks
import TcpLayer.Effect.SendStore.Arrive.TakeWindow

/-! # `arrive::Conn::accept_ack` keeps the send buffer's storage

A run of `arrive.Conn.accept_ack` on the row `self` answers a row whose send buffer has the
storage of `self`'s (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.arrive.Conn.accept_ack»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : Std.U8}
    {ack : Std.U64}
    {x0 : arrive.Step}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.accept_ack coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg sack sack_len ack = ok (x0, r)) :
    r.send_buffer.storage = self.send_buffer.storage := by
  unfold _root_.fictionet_layer_tcp.arrive.Conn.accept_ack at h
  store_walk

end TcpSendStore
