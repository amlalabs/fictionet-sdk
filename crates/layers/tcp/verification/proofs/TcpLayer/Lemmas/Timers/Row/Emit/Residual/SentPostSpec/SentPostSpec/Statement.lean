import TcpLayer.Effect.Output.SentProbe
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentTextCwr
import TcpLayer.Lemmas.Timers.Waits

/-! # The row after `Conn::sent`: the statement

`SentPost` says what `Conn::sent` leaves beyond `SentCorePreserved` and `SentCursor`. `sent_post_spec` proves it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersRowEmitResidual

/-- The zero-window probe mark of `sent` (RFC 9293 section 3.8.6.1, `sent_zwp`): a segment
with no SYN and with text or a FIN at SND.UNA sent into a zero send window sets `probe_answered` to `No` (outside SYN-SENT,
where `COLD_TX` is set); any other segment keeps it. -/
def ProbeSent {B E : Type} (pl : output.Plan) (x y : conn.Conn B E) : Prop :=
  (¬ (x.incarnation.send.window = 0#u64 ∧ (pl.flags &&& arrive.SYN) = 0#u8 ∧ TcpEffect.AsksWindow x.incarnation.send pl) →
    y.incarnation.probe_answered = x.incarnation.probe_answered) ∧
  (x.incarnation.send.window = 0#u64 →
    (match x.incarnation.state with | .Closed | .Listen | .SynSent => false | _ => true) = true →
    (pl.flags &&& arrive.SYN) = 0#u8 → TcpEffect.AsksWindow x.incarnation.send pl →
    y.incarnation.probe_answered = conn.Answered.No)

/-- `ProbeSent` reads the window, SND.UNA, the state and mark of its first row and the mark of its second. -/
theorem probeSent_congr {B E : Type} {pl : output.Plan} {x y x' y' : conn.Conn B E}
    (h : ProbeSent pl x y) (hw : x'.incarnation.send.window = x.incarnation.send.window)
    (hu : x'.incarnation.send.una = x.incarnation.send.una)
    (hst : (match x'.incarnation.state with | .Closed | .Listen | .SynSent => false | _ => true) =
      (match x.incarnation.state with | .Closed | .Listen | .SynSent => false | _ => true))
    (hpa : x'.incarnation.probe_answered = x.incarnation.probe_answered)
    (hpa' : y'.incarnation.probe_answered = y.incarnation.probe_answered) :
    ProbeSent pl x' y' := by
  unfold ProbeSent TcpEffect.AsksWindow at h ⊢
  rw [hw, hu, hst, hpa, hpa']
  exact h

/-- Exact post-state properties of `output.Conn.sent` beyond `SentCorePreserved` and `SentCursor`. -/
structure SentPost {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lwB : PoolProofs.Lawful bR bM)
    (c c1 : conn.Conn B E) (b : output.Built) (now end1 : U64) : Prop where
  cold_mask_sound : ColdMaskSound c1
  -- a repeated SYN,ACK caps the window at one SMSS (`TcpEffect.sentHandshakeFields`)
  congestion_eq : c1.incarnation.congestion = { c.incarnation.congestion with
    cwnd := (TcpEffect.sentHandshakeFields c b.plan c.incarnation.send.max c1.incarnation.send).1 }
  cc_eq : c1.incarnation.cc = c.incarnation.cc
  ts_offset_eq : c1.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset
  ts_sent : TsSent b.plan now c c1
  probe_sent : ProbeSent b.plan c c1
  path_mss_eq : c1.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss
  -- a SYN,ACK sent clears the owed first SYN,ACK
  first_syn_ack_eq : c1.incarnation.send_cold.first_syn_ack =
    if (b.plan.flags &&& arrive.ACK) ≠ 0#u8 ∧
        ((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) ≠ 0#u8 then
      conn.FirstSynAck.Gone
    else c.incarnation.send_cold.first_syn_ack
  r2_syn_ms_eq : c1.incarnation.retrans.r2_syn_ms = c.incarnation.retrans.r2_syn_ms
  next_rtt_config_eq : c1.next_rtt_config = c.next_rtt_config
  ecn_cwr_eq : c1.incarnation.ecn.cwr_owed = sentCwrAfter c b.plan c.incarnation.send.max
  ecn_ece_eq : c1.incarnation.ecn.ece_owed = c.incarnation.ecn.ece_owed
  -- a repeated SYN,ACK moves the ECN boundary to the data end
  ecn_reduced_eq : c1.incarnation.ecn.reduced_until =
    (TcpEffect.sentHandshakeFields c b.plan c.incarnation.send.max c1.incarnation.send).2
  ecn_hold_kept : c1.incarnation.ecn.timer_hold = c.incarnation.ecn.timer_hold
  ecn_hold_end_kept : c1.incarnation.ecn.hold_end = c.incarnation.ecn.hold_end
  fin_eq :
    c1.incarnation.send.fin =
      if (((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) then
        conn.Fin.Sent (UScalar.mk (BitVec.ofNat 64 (b.plan.seq.val + b.plan.text.val)))
      else c.incarnation.send.fin
  state_eq :
    c1.incarnation.state =
      if (((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) then
        match c.incarnation.state with
        | .SynReceived | .Established => .FinWait1
        | .CloseWait => .LastAck
        | s => s
      else c.incarnation.state
  reopen_eq :
    c1.reopen =
      if (((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) then
        match c.incarnation.state with
        | .SynReceived => { c.reopen with from_tw := false }
        | _ => c.reopen
      else c.reopen
  ack_set : (b.plan.flags &&& arrive.ACK) ≠ 0#u8 →
    c1.incarnation.ack_owed = false ∧
    c1.incarnation.last_ack_sent = c.incarnation.recv.next ∧
    c1.incarnation.timers.ack = seq.FAR ∧
    c1.incarnation.recv.unacknowledged = 0#u8 ∧
    c.incarnation.recv.edge.val ≤ c1.incarnation.recv.edge.val ∧
    c1.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤
      ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val) ∧
    c1.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824 ∧
    c1.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 65535 * 2 ^ c.incarnation.agreed.receive_shift.val ∧
    c1.incarnation.recv.edge.val < seq.LIMIT.val - 1 ∧
    ((((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) = 0#u8) →
      c1.incarnation.recv.edge.val =
        max c.incarnation.recv.edge.val
          (c.incarnation.recv.next.val + b.window.val * 2 ^ c.incarnation.agreed.receive_shift.val)) ∧
    ((((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) ≠ 0#u8) →
      c1.incarnation.recv.edge.val =
        max c.incarnation.recv.edge.val (c.incarnation.recv.next.val + b.window.val))
  ack_clear : (b.plan.flags &&& arrive.ACK) = 0#u8 →
    c1.incarnation.ack_owed = c.incarnation.ack_owed ∧
    c1.incarnation.last_ack_sent = c.incarnation.last_ack_sent ∧
    c1.incarnation.timers.ack = c.incarnation.timers.ack ∧
    c1.incarnation.recv.unacknowledged = c.incarnation.recv.unacknowledged ∧
    c1.incarnation.recv.edge = c.incarnation.recv.edge
  -- the timer stops, or runs on, or starts; after a probe of a closed window it waits for the next one
  persist_eq :
    (¬ TcpLayerTopTimersWaits.Waits c1 ∨ c1.incarnation.send.max ≠ c1.incarnation.send.una → c1.incarnation.timers.persist = seq.FAR) ∧
    (TcpLayerTopTimersWaits.Waits c1 ∧ c1.incarnation.send.max = c1.incarnation.send.una →
      (c1.incarnation.timers.persist = c.incarnation.timers.persist ∧ c.incarnation.timers.persist ≠ seq.FAR) ∨
      c1.incarnation.timers.persist.val = min (now.val + TcpLayerTopTimersEmitRow.persistDelay c1) seq.FAR.val ∨
      c1.incarnation.timers.persist.val = min (now.val + (TcpEffect.sentProbeMs c).val) seq.FAR.val)
  idle_off : c.incarnation.idle = conn.Idle.Off →
    c1.incarnation.keep_alive_at = c.incarnation.keep_alive_at ∧
    c1.incarnation.user_timeout_at = c.incarnation.user_timeout_at ∧
    c1.incarnation.timers.idle = c.incarnation.timers.idle ∧
    c1.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧
    c1.incarnation.probes_unanswered = c.incarnation.probes_unanswered ∧
    c1.incarnation.keep_alive_from = c.incarnation.keep_alive_from
  idle_on : c.incarnation.idle = conn.Idle.On →
    c1.incarnation.keep_alive_at.val = keepAliveDeadline c1 ∧
    c1.incarnation.user_timeout_at.val = userTimeoutDeadline c1 ∧
    c1.incarnation.timers.idle.val = min c1.incarnation.keep_alive_at.val c1.incarnation.user_timeout_at.val ∧
    (c1.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∨ c1.incarnation.keep_alive_from = now) ∧
    (c.settings.keep_alive_ms = seq.FAR → c1.incarnation.keep_alive_owed = conn.KeepAlive.No)
  probes_unanswered_eq : c1.incarnation.probes_unanswered =
    match c.incarnation.idle with
    | .On =>
      if b.plan.seq.val < c.incarnation.send.una.val ∧ b.plan.text = 0#u64 ∧
          (b.plan.flags &&& arrive.FIN) = 0#u8 ∧ TcpEffect.probing c = false then
        core.num.U8.saturating_add c.incarnation.probes_unanswered 1#u8
      else c.incarnation.probes_unanswered
    | .Off => c.incarnation.probes_unanswered
  keep_alive_from_eq : c1.incarnation.keep_alive_from =
    match c.incarnation.idle with
    | .On =>
      if b.plan.seq.val < c.incarnation.send.una.val ∧ b.plan.text = 0#u64 ∧
          (b.plan.flags &&& arrive.FIN) = 0#u8 ∧ TcpEffect.probing c = false then now
      else c.incarnation.keep_alive_from
    | .Off => c.incarnation.keep_alive_from
  -- the first segment after a pause starts the retry clock
  retry_since : c1.incarnation.retrans.retry_since = c.incarnation.retrans.retry_since ∨
    c1.incarnation.retrans.retry_since = now
  first_handoff_cleared_or_kept :
    c1.incarnation.retrans.first_handoff = .None ∨
      c1.incarnation.retrans.first_handoff = c.incarnation.retrans.first_handoff
  una_since_le : c.incarnation.retrans.una_since.val ≤ now.val → c1.incarnation.retrans.una_since.val ≤ now.val
  probe_since_ok : (c.incarnation.retrans.probe_since = seq.FAR ∨ c.incarnation.retrans.probe_since.val ≤ now.val) →
    (c1.incarnation.retrans.probe_since = seq.FAR ∨ c1.incarnation.retrans.probe_since.val ≤ now.val)
  probe_answered_le : c1.incarnation.probe_answered = conn.Answered.Yes → c.incarnation.probe_answered = conn.Answered.Yes
  keep_alive_owed_no : c.incarnation.keep_alive_owed = conn.KeepAlive.No → c1.incarnation.keep_alive_owed = conn.KeepAlive.No
  wake_eq :
    (c.incarnation.timers.wake.val =
      min c.incarnation.timers.retransmit.val
        (min c.incarnation.timers.ack.val
          (min c.incarnation.timers.time_wait.val
            (min c.incarnation.timers.persist.val c.incarnation.timers.idle.val)))) →
    c1.incarnation.timers.wake.val =
      min c1.incarnation.timers.retransmit.val
        (min c1.incarnation.timers.ack.val
          (min c1.incarnation.timers.time_wait.val
            (min c1.incarnation.timers.persist.val c1.incarnation.timers.idle.val)))
  owes_kept :
    (c1.incarnation.ack_owed = true ∨
     TcpEffect.finUnsent c1 = true ∨
     c1.incarnation.resend ≠ conn.Resend.No ∨
     c1.incarnation.keep_alive_owed = conn.KeepAlive.Owed ∨
     c1.reset ≠ conn.Reset.None ∨
     c1.incarnation.send.next = c1.incarnation.send.iss ∨
     (0 < c1.send_buffer.len.val - (c1.incarnation.send.next.val - c1.incarnation.send.una.val) ∧
       c1.incarnation.send.next = c1.incarnation.send.una)) →
    c1.owes = c.owes

end TcpLayerTopTimersRowEmitResidual
