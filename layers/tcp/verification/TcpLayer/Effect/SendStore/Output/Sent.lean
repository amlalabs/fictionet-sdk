import TcpLayer.Effect.SendStore.Walk
import TcpLayer.Effect.Output.Sent
import TcpLayer.Effect.SendStore.Output.Resent
import TcpLayer.Effect.SendStore.Alive.IdleSent
import TcpLayer.Effect.SendStore.Output.AfterFinSent
import TcpLayer.Effect.SendStore.Output.SentKarn
import TcpLayer.Effect.SendStore.Arrive.OfferedSyn
import TcpLayer.Effect.SendStore.Arrive.Offered
import TcpLayer.Effect.SendStore.Output.SentCold
import TcpLayer.Effect.SendStore.Alive.ArmIdle

/-! # `output::Conn::sent` keeps the send buffer's storage

Read stage by stage from its run (`TcpEffect.sent_effect`): each stage
answers a row whose send buffer has the storage of the row it was given. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.output.Conn.sent» {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E} {built : output.Built} {now : U64} {r : conn.Conn B E}
    (h : output.Conn.sent iR iM eR eM self built now = ok r) :
    r.send_buffer.storage = self.send_buffer.storage := by
  cases (TcpEffect.sent_effect iR iM eR eM self built now r).mp h with
  | @mk f0 f1 s1 s2 s3 s4 s5 s6 s7 out dataEnd endSeq idle t1 t2 repair resend idleR endR karn
      frec ack retrans synfin tail =>
    have e1 : s1.send_buffer.storage = self.send_buffer.storage := by
      cases resend <;> (store_facts; store_close)
    have e2 : s2.send_buffer.storage = s1.send_buffer.storage := by
      cases idleR <;> (store_facts; store_close)
    have e3 : s3.send_buffer.storage = s2.send_buffer.storage := by
      cases endR <;> (store_facts; store_close)
    have e4 : s4.send_buffer.storage = s3.send_buffer.storage := by
      cases karn <;> (store_facts; store_close)
    have e5 : s5.send_buffer.storage = s4.send_buffer.storage := by
      cases ack <;> (store_facts; store_close)
    have e6 : s6.send_buffer.storage = s5.send_buffer.storage := by
      cases retrans <;> (store_facts; store_close)
    have e7 : s7.send_buffer.storage = s6.send_buffer.storage := by
      cases synfin <;> (store_facts; store_close)
    have e8 : r.send_buffer.storage = s7.send_buffer.storage := by
      cases tail with
      | @mk unsent persistTimer tc3 moreText s8 s9 _ _ arm settle _ =>
        have a8 : s8.send_buffer.storage = s7.send_buffer.storage := by
          cases arm <;> (store_facts; store_close)
        have a9 : s9.send_buffer.storage = s8.send_buffer.storage := by
          cases settle <;> rfl
        unfold TcpEffect.sentFinalRow
        split <;> exact a9.trans a8
    rw [e8, e7, e6, e5, e4, e3, e2, e1]

end TcpSendStore
