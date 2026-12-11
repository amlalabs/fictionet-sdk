import TcpLayer.Effect.SendStore.Walk
import TcpLayer.Effect.Arrive.AcceptAck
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
storage of `self`'s, read stage by stage from its run (`TcpEffect.accept_ack_effect`). -/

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
  cases (TcpEffect.accept_ack_effect _ _ _ _ self seg sack sack_len ack (x0, r)).mp h with
  | time_wait => rfl
  | @active offered newSack eceBlock s1 s2 s3 s4 s5 s6 s7 out _ _ sackS eceS ackS recS winS zwpS idleS after =>
    have e1 : s1.send_buffer.storage = self.send_buffer.storage := by
      cases sackS <;> (store_facts; store_close)
    have e2 : s2.send_buffer.storage = s1.send_buffer.storage := by
      cases eceS <;> (store_facts; store_close)
    have e3 : s3.send_buffer.storage = s2.send_buffer.storage := by
      cases ackS <;> (store_facts; store_close)
    have e4 : s4.send_buffer.storage = s3.send_buffer.storage := by
      cases recS <;> (store_facts; store_close)
    have e5 : s5.send_buffer.storage = s4.send_buffer.storage := by
      cases winS <;> (store_facts; store_close)
    have e6 : s6.send_buffer.storage = s5.send_buffer.storage := by
      cases zwpS <;> (store_facts; store_close)
    have e7 : s7.send_buffer.storage = s6.send_buffer.storage := by
      cases idleS <;> (store_facts; store_close)
    have e8 : r.send_buffer.storage = s7.send_buffer.storage :=
      TcpSendStore.«fictionet_layer_tcp.arrive.Conn.after_ack» after
    rw [e8, e7, e6, e5, e4, e3, e2, e1]

end TcpSendStore
