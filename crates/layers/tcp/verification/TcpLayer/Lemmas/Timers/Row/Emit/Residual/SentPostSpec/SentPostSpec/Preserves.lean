import TcpLayer.Lemmas.Timers.Waits
import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Alive.IdleSent
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Min5Perm
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Timers.Burst.Host.BuildHeaderLen
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.ColdTail
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Emit.Sent.SentColdRetryFields
import TcpLayer.Lemmas.Timers.Emit.Sent.SentColdTimerEnd
import TcpLayer.Lemmas.Timers.Plan.SendablePickTotal
import TcpLayer.Lemmas.Timers.RowUnsent.Sent.SentStep3Total
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentAckStep
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentTextCwr
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Effect.Output.Resent
import TcpLayer.Effect.Output.Sent
import TcpLayer.Effect.Output.SentCold
import TcpLayer.Effect.Output.SentZwp
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Fields

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersBurstSent (PlanFacts SentCursor sent_cursor sent_retransmit_timer
  sent_retransmit_armed sent_retransmit_armed_of_finite_hold sent_established_fin_frame)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

section SentPostSpec

/-- The zero-window probe mark of `sent` (RFC 9293 section 3.8.6.1, `sent_zwp`): a segment
with no SYN and one octet at SND.UNA sent into a zero send window sets `probe_answered` to `No` (outside SYN-SENT,
where `COLD_TX` is set); any other segment keeps it. -/
def ProbeSent {B E : Type} (pl : output.Plan) (x y : conn.Conn B E) : Prop :=
  (¬ (x.incarnation.send.window = 0#u64 ∧ (pl.flags &&& arrive.SYN) = 0#u8 ∧ TcpEffect.ProbeText x.incarnation.send pl) →
    y.incarnation.probe_answered = x.incarnation.probe_answered) ∧
  (x.incarnation.send.window = 0#u64 →
    (match x.incarnation.state with | .Closed | .Listen | .SynSent => false | _ => true) = true →
    (pl.flags &&& arrive.SYN) = 0#u8 → TcpEffect.ProbeText x.incarnation.send pl →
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
  unfold ProbeSent TcpEffect.ProbeText at h ⊢
  rw [hw, hu, hst, hpa, hpa']
  exact h

/-- With no text, `ProbeSent` keeps the mark. -/
theorem probeSent_text0 {B E : Type} {pl : output.Plan} {x y : conn.Conn B E}
    (h0 : pl.text = 0#u64)
    (hpa : y.incarnation.probe_answered = x.incarnation.probe_answered) : ProbeSent pl x y := by
  exact ⟨fun _ => hpa, fun _ _ _ hp => absurd hp (TcpEffect.not_probeText_of_no_text h0)⟩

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
  probe_at_sent : ProbeAtSent b.plan c.incarnation.send.max c c1
  ecn_cwr_eq : c1.incarnation.ecn.cwr_owed = sentCwrAfter c b.plan c.incarnation.send.max
  ecn_ece_eq : c1.incarnation.ecn.ece_owed = c.incarnation.ecn.ece_owed
  -- a repeated SYN,ACK moves the ECN boundary to the data end
  ecn_reduced_eq : c1.incarnation.ecn.reduced_until =
    (TcpEffect.sentHandshakeFields c b.plan c.incarnation.send.max c1.incarnation.send).2
  ecn_hold_le : c1.incarnation.ecn.timer_hold = true → c.incarnation.ecn.timer_hold = true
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
  persist_eq :
    (¬ TcpLayerTopTimersWaits.Waits c1 ∨ c1.incarnation.send.max ≠ c1.incarnation.send.una → c1.incarnation.timers.persist = seq.FAR) ∧
    (TcpLayerTopTimersWaits.Waits c1 ∧ c1.incarnation.send.max = c1.incarnation.send.una →
      (c1.incarnation.timers.persist = c.incarnation.timers.persist ∧ c.incarnation.timers.persist ≠ seq.FAR ∧
        b.plan.text = 0#u64) ∨
      c1.incarnation.timers.persist.val = min (now.val + TcpLayerTopTimersEmitRow.persistDelay c1) seq.FAR.val)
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
          (b.plan.flags &&& arrive.FIN) = 0#u8 then
        core.num.U8.saturating_add c.incarnation.probes_unanswered 1#u8
      else c.incarnation.probes_unanswered
    | .Off => c.incarnation.probes_unanswered
  keep_alive_from_eq : c1.incarnation.keep_alive_from =
    match c.incarnation.idle with
    | .On =>
      if b.plan.seq.val < c.incarnation.send.una.val ∧ b.plan.text = 0#u64 ∧
          (b.plan.flags &&& arrive.FIN) = 0#u8 then now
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
  retransmit_kept_empty : end1 = b.plan.seq →
    c1.incarnation.timers.retransmit = c.incarnation.timers.retransmit


namespace SentPostSpecInternal

/-- Steps 7-9 tail of `output.Conn.sent` factored out to avoid re-elaborating the continuation. -/
def sentTailExec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self6 : conn.Conn B E) (tc1 : Bool) (now : U64) (idle : Bool) : Result (conn.Conn B E) := do
  let unsent ← conn.Conn.unsent bR bM eR eM self6
  let (i27, timer_changed2) ←
    if (!TcpEffect.waitsWith self6 unsent) || (self6.incarnation.send.max != self6.incarnation.send.una) then
      if self6.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
      else ok (self6.incarnation.timers.persist, tc1)
    else
      if self6.incarnation.timers.persist = seq.FAR then do
        let i28 ← output.Conn.persist_ms bR bM eR eM self6
        ok (core.num.U64.saturating_add now i28, true)
      else ok (self6.incarnation.timers.persist, tc1)
  let self7 ←
    if idle then
      alive.Conn.arm_idle bR bM eR eM
        { self6 with incarnation := { self6.incarnation with timers := { self6.incarnation.timers with persist := i27 } } }
    else
      ok { self6 with incarnation := { self6.incarnation with timers := { self6.incarnation.timers with persist := i27 } } }
  let self8 ←
    if timer_changed2 then do
      let t1 ← conn.Timers.settle self7.incarnation.timers
      ok { self7 with incarnation := { self7.incarnation with timers := t1 } }
    else ok self7
  let (self9, more_text) ←
    if unsent > 0#u64 then do
      let (n, b8) ← match self8.settings.nagle with
        | conn.Nagle.On => ok (conn.Nagle.On, false)
        | conn.Nagle.Off => ok (conn.Nagle.Off, true)
      let b9 ← seq.reached self8.incarnation.timers.persist self8.now
      ok ({ self8 with settings := { self8.settings with nagle := n } },
        (((unsent >= self8.incarnation.agreed.send_mss) || b8) ||
        (self8.incarnation.send.next = self8.incarnation.send.una)) || b9)
    else ok (self8, false)
  ok (TcpEffect.sentFinalRow self9 more_text)

theorem sent_cold_probe {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x y : conn.Conn B E) (pl : output.Plan) (prev_max end1 now : U64)
    (hcmsx : ColdMaskSound x)
    (hy : output.Conn.sent_cold bR bM eR eM x pl prev_max end1 now = ok y) :
    ProbeSent pl x y := by
  obtain ⟨_, hcnt⟩ := TcpLayerTopTimersEmitSent.sent_cold_counted bR bM eR eM hy
  obtain ⟨y', hy', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp1, hp2⟩ :=
    TcpLayerTopTimersEmitSent.sent_cold_spec bR bM eR eM x pl prev_max end1 now hcnt hcmsx
  obtain rfl := ok_inj (hy.symm.trans hy')
  refine ⟨hp1, fun hw hst hs ht => hp2 hw hs ht ?_⟩
  have hct : coldTx x = true := by
    unfold coldTx
    simp [conn.Conn.send, conn.Conn.state, hw]
    exact Or.inl (Or.inl (Or.inr hst))
  exact hcmsx.1 hct

/-- Field preservation from `self5` to `s` across Step 6 of `output.Conn.sent`. -/
def SentMidPres {B E : Type} (pl : output.Plan) (prev_max _end1 now : U64) (self5 s : conn.Conn B E) : Prop :=
  s.incarnation.state = self5.incarnation.state ∧ s.reopen = self5.reopen ∧
  s.incarnation.send = self5.incarnation.send ∧ s.incarnation.recv = self5.incarnation.recv ∧
  s.incarnation.agreed = self5.incarnation.agreed ∧ s.incarnation.congestion = self5.incarnation.congestion ∧
  s.incarnation.cc = self5.incarnation.cc ∧ s.incarnation.rtt = self5.incarnation.rtt ∧
  s.incarnation.ecn.ece_owed = self5.incarnation.ecn.ece_owed ∧
  s.incarnation.ecn.reduced_until = self5.incarnation.ecn.reduced_until ∧
  (s.incarnation.ecn.timer_hold = true → self5.incarnation.ecn.timer_hold = true) ∧
  (s.incarnation.ecn.timer_hold, s.incarnation.ecn.hold_end) =
    (self5.incarnation.ecn.timer_hold, self5.incarnation.ecn.hold_end) ∧
  s.incarnation.timers.ack = self5.incarnation.timers.ack ∧
  s.incarnation.timers.time_wait = self5.incarnation.timers.time_wait ∧
  s.incarnation.timers.idle = self5.incarnation.timers.idle ∧
  s.incarnation.timers.wake = self5.incarnation.timers.wake ∧
  s.incarnation.retrans.r2_syn_ms = self5.incarnation.retrans.r2_syn_ms ∧
  s.incarnation.idle = self5.incarnation.idle ∧
  s.incarnation.ack_owed = self5.incarnation.ack_owed ∧
  s.incarnation.last_ack_sent = self5.incarnation.last_ack_sent ∧
  s.incarnation.keep_alive_owed = self5.incarnation.keep_alive_owed ∧
  s.incarnation.probes_unanswered = self5.incarnation.probes_unanswered ∧
  s.incarnation.keep_alive_from = self5.incarnation.keep_alive_from ∧
  (s.incarnation.retrans.retry_since = self5.incarnation.retrans.retry_since ∨
    s.incarnation.retrans.retry_since = now) ∧
  s.incarnation.keep_alive_at = self5.incarnation.keep_alive_at ∧
  s.incarnation.user_timeout_at = self5.incarnation.user_timeout_at ∧
  s.incarnation.send_cold.ts_offset = self5.incarnation.send_cold.ts_offset ∧
  (s.incarnation.send_cold.path_mss, s.incarnation.send_cold.first_syn_ack) = (self5.incarnation.send_cold.path_mss, self5.incarnation.send_cold.first_syn_ack) ∧
  s.settings = self5.settings ∧ s.owes = self5.owes ∧ s.reset = self5.reset ∧
  s.send_buffer = self5.send_buffer ∧ s.recv_buffer = self5.recv_buffer ∧
  (self5.incarnation.retrans.una_since.val ≤ now.val → s.incarnation.retrans.una_since.val ≤ now.val) ∧
  ((self5.incarnation.retrans.probe_since = seq.FAR ∨ self5.incarnation.retrans.probe_since.val ≤ now.val) →
    (s.incarnation.retrans.probe_since = seq.FAR ∨ s.incarnation.retrans.probe_since.val ≤ now.val)) ∧
  (s.incarnation.probe_answered = conn.Answered.Yes → self5.incarnation.probe_answered = conn.Answered.Yes) ∧
  (s.incarnation.retrans.first_handoff = .None ∨
    s.incarnation.retrans.first_handoff = self5.incarnation.retrans.first_handoff) ∧
  s.incarnation.ecn.cwr_owed = sentCwrAfter self5 pl prev_max ∧
  TsSent pl now self5 s ∧
  ProbeSent pl self5 s ∧
  ProbeAtSent pl prev_max self5 s

/-- Output of Step 6 handed into Steps 7-9 (`sentTailExec`). -/
def SentMidOut {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self5 c1 : conn.Conn B E) (pl : output.Plan) (prev_max end1 now : U64) (tc0 idle : Bool) : Prop :=
  ∃ (self6 : conn.Conn B E) (tc1 : Bool),
    sentTailExec bR bM eR eM self6 tc1 now idle = ok c1 ∧
    ColdMaskSound self6 ∧
    SentMidPres pl prev_max end1 now self5 self6 ∧
    (tc1 = false → self6.incarnation.timers = self5.incarnation.timers ∧ tc0 = false) ∧
    (self6.incarnation.timers.persist = self5.incarnation.timers.persist ∧ pl.text = 0#u64 ∨
      self6.incarnation.timers.persist = seq.FAR) ∧
    (end1 = pl.seq → self6.incarnation.timers.retransmit = self5.incarnation.timers.retransmit)

theorem sent_post_finish {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self5 c1 s_in : conn.Conn B E) (pl : output.Plan) (prev_max end1 now : U64)
    (syn_fin : U8) (tc0 idle tc_in : Bool)
    (hcms_in : ColdMaskSound s_in)
    (hpers_in : s_in.incarnation.timers.persist = self5.incarnation.timers.persist ∧ pl.text = 0#u64 ∨
      s_in.incarnation.timers.persist = seq.FAR)
    (htc_in : tc_in = false → s_in.incarnation.timers = self5.incarnation.timers ∧ tc0 = false)
    (hret_in : end1 = pl.seq → s_in.incarnation.timers.retransmit = self5.incarnation.timers.retransmit)
    (hs_eqs : SentMidPres pl prev_max end1 now self5 s_in)
    (hrest : (do
      let self6 ←
        if syn_fin != 0#u8 then
          if pl.text = 0#u64 then
            if (s_in.incarnation.cold_mask &&& conn.COLD_TX != 0#u8) = true then
              output.Conn.sent_cold bR bM eR eM s_in pl prev_max end1 now
            else ok s_in
          else ok s_in
        else ok s_in
      sentTailExec bR bM eR eM self6 tc_in now idle) = ok c1) :
    SentMidOut bR bM eR eM self5 c1 pl prev_max end1 now tc0 idle := by
  obtain ⟨self6, hs6, hrest⟩ := bind_ok_inv hrest
  have cwrKept : self6.incarnation.ecn.cwr_owed = s_in.incarnation.ecn.cwr_owed := by
    have run := hs6
    split at run
    · split at run
      · rename_i noText
        split at run
        · simpa [sentCwrAfter, noText] using sent_cold_cwr bR bM eR eM hcms_in run
        · obtain rfl := ok_inj run; rfl
      · obtain rfl := ok_inj run; rfl
    · obtain rfl := ok_inj run; rfl
  have hs6_s : SentColdPres now s_in self6 := by
    split at hs6
    · split at hs6
      · split at hs6
        · exact sent_cold_preserves bR bM eR eM s_in self6 pl prev_max end1 now hcms_in hs6
        · obtain rfl := ok_inj hs6
          exact ⟨hcms_in, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, id, rfl⟩
      · obtain rfl := ok_inj hs6
        exact ⟨hcms_in, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, id, rfl⟩
    · obtain rfl := ok_inj hs6
      exact ⟨hcms_in, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, id, rfl⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, coldHandoff⟩ := hs6_s
  rcases hs_eqs with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11_le, g11_kp, g12, g13, g14, g15, g16,
    g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, g35, midHandoff, midCwr,
    midTs, midPr, midPat⟩
  have probeAtKept : self6.incarnation.retrans.probe_at = s_in.incarnation.retrans.probe_at := by
    have run := hs6
    split at run
    · split at run
      · rename_i noText
        split at run
        · rcases TcpLayerTopTimersEmitSent.sent_cold_probe_at bR bM eR eM s_in self6 pl prev_max end1 now run
            with h | ⟨-, -, h⟩
          · exact h
          · rw [h]; unfold TcpLayerTopTimersEmitSent.probeAtAfter
            rw [ite_eq_right (fun hc => by rw [noText] at hc; exact absurd hc.2.2.1 (by decide))]
        · obtain rfl := ok_inj run; rfl
      · obtain rfl := ok_inj run; rfl
    · obtain rfl := ok_inj run; rfl
  have probeKept : self6.incarnation.probe_answered = s_in.incarnation.probe_answered := by
    have run := hs6
    split at run
    · split at run
      · rename_i noText
        split at run
        · exact (sent_cold_probe bR bM eR eM s_in self6 pl prev_max end1 now hcms_in run).1
            (fun h => TcpEffect.not_probeText_of_no_text noText h.2.2)
        · obtain rfl := ok_inj run; rfl
      · obtain rfl := ok_inj run; rfl
    · obtain rfl := ok_inj run; rfl
  have tsKept : self6.incarnation.send_cold.ts_bytes = s_in.incarnation.send_cold.ts_bytes ∧
      self6.incarnation.send_cold.ts_bytes_at = s_in.incarnation.send_cold.ts_bytes_at := by
    have run := hs6
    split at run
    · split at run
      · rename_i noText
        split at run
        · exact (sent_cold_ts bR bM eR eM s_in self6 pl prev_max end1 now hcms_in run).2 (Or.inr noText)
        · obtain rfl := ok_inj run; exact ⟨rfl, rfl⟩
      · obtain rfl := ok_inj run; exact ⟨rfl, rfl⟩
    · obtain rfl := ok_inj run; exact ⟨rfl, rfl⟩
  exact ⟨self6, tc_in, hrest, h1,
    ⟨h2.trans g1, h3.trans g2, h4.trans g3, h5.trans g4, h6.trans g5,
      h7.trans g6, h8.trans g7, h9.trans g8, h10.trans g9, h11.trans g10,
      fun ht => g11_le ((congrArg Prod.fst h12).symm.trans ht), h12.trans g11_kp,
      (congrArg conn.Timers.ack h13).trans g12, (congrArg conn.Timers.time_wait h13).trans g13,
      (congrArg conn.Timers.idle h13).trans g14, (congrArg conn.Timers.wake h13).trans g15,
      h14.trans g16, h16.trans g17, h17.trans g18, h18.trans g19, h19.trans g20, h20.trans g21,
      h21.trans g22, by rw [h22]; exact g23, h23.trans g24, h24.trans g25, h25.trans g26, h26.trans g27,
      h27.trans g28, h28.trans g29, h29.trans g30, h30.trans g31, h31.trans g32,
      fun hu => by rw [h15]; exact g33 hu,
      fun hp => h32 (g34 hp),
      (fun hp => g35 (h33 hp)),
      by rw [coldHandoff]; exact midHandoff, cwrKept.trans midCwr,
      tsSent_congr midTs rfl rfl rfl tsKept.1 tsKept.2,
      probeSent_congr midPr rfl rfl rfl rfl probeKept, probeAtSent_right midPat probeAtKept⟩,
    fun htc => ⟨h13.trans (htc_in htc).1, (htc_in htc).2⟩,
    by rw [h13]; exact hpers_in,
    fun he => (congrArg conn.Timers.retransmit h13).trans (hret_in he)⟩

/-- Standalone preservation of Steps 7-9 (`sentTailExec`) of `output.Conn.sent`. -/
theorem sent_tail_preserves {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c self6 c1 : conn.Conn B E) (pl : output.Plan) (now : U64) (tc1 idle : Bool)
    (hiss_una : self6.incarnation.send.iss.val ≤ self6.incarnation.send.una.val)
    (hidle_iff : idle = (match c.incarnation.idle with | .On => true | .Off => false))
    (hpers_in : self6.incarnation.timers.persist = c.incarnation.timers.persist ∧ pl.text = 0#u64 ∨
      self6.incarnation.timers.persist = seq.FAR)
    (htc_in : tc1 = false → self6.incarnation.timers = c.incarnation.timers ∧ idle = false)
    (htail : sentTailExec bR bM eR eM self6 tc1 now idle = ok c1) :
    c1 = { self6 with incarnation := c1.incarnation, owes := c1.owes } ∧
    c1.incarnation = { self6.incarnation with
      keep_alive_at := c1.incarnation.keep_alive_at,
      user_timeout_at := c1.incarnation.user_timeout_at,
      timers := c1.incarnation.timers } ∧
    c1.incarnation.timers.retransmit = self6.incarnation.timers.retransmit ∧
    c1.incarnation.timers.time_wait = self6.incarnation.timers.time_wait ∧
    c1.incarnation.timers.ack = self6.incarnation.timers.ack ∧
    ((¬ TcpLayerTopTimersWaits.Waits c1 ∨
        c1.incarnation.send.max ≠ c1.incarnation.send.una → c1.incarnation.timers.persist = seq.FAR) ∧
     (TcpLayerTopTimersWaits.Waits c1 ∧
        c1.incarnation.send.max = c1.incarnation.send.una →
        (c1.incarnation.timers.persist = c.incarnation.timers.persist ∧
          c.incarnation.timers.persist ≠ seq.FAR ∧ pl.text = 0#u64) ∨
        c1.incarnation.timers.persist.val = min (now.val + TcpLayerTopTimersEmitRow.persistDelay c1) seq.FAR.val)) ∧
    (c.incarnation.idle = .Off →
      c1.incarnation.keep_alive_at = self6.incarnation.keep_alive_at ∧
      c1.incarnation.user_timeout_at = self6.incarnation.user_timeout_at ∧
      c1.incarnation.timers.idle = self6.incarnation.timers.idle) ∧
    (c.incarnation.idle = .On →
      c1.incarnation.keep_alive_at.val = keepAliveDeadline c1 ∧
      c1.incarnation.user_timeout_at.val = userTimeoutDeadline c1 ∧
      c1.incarnation.timers.idle.val = min c1.incarnation.keep_alive_at.val c1.incarnation.user_timeout_at.val) ∧
    ((c.incarnation.timers.wake.val =
        min c.incarnation.timers.retransmit.val (min c.incarnation.timers.ack.val
          (min c.incarnation.timers.time_wait.val (min c.incarnation.timers.persist.val c.incarnation.timers.idle.val)))) →
      c1.incarnation.timers.wake.val =
        min c1.incarnation.timers.retransmit.val (min c1.incarnation.timers.ack.val
          (min c1.incarnation.timers.time_wait.val (min c1.incarnation.timers.persist.val c1.incarnation.timers.idle.val)))) ∧
    ((c1.incarnation.ack_owed = true ∨ TcpEffect.finUnsent c1 = true ∨
      c1.incarnation.resend ≠ conn.Resend.No ∨ c1.incarnation.keep_alive_owed = conn.KeepAlive.Owed ∨
      c1.reset ≠ conn.Reset.None ∨ c1.incarnation.send.next = c1.incarnation.send.iss ∨
      (0 < c1.send_buffer.len.val - (c1.incarnation.send.next.val - c1.incarnation.send.una.val) ∧
        c1.incarnation.send.next = c1.incarnation.send.una)) →
      c1.owes = self6.owes) := by
  unfold sentTailExec at htail
  obtain ⟨u6, hu6, htail⟩ := bind_ok_inv htail
  have hu6_val : u6.val = self6.send_buffer.len.val -
      (self6.incarnation.send.next.val - self6.incarnation.send.una.val) := by
    obtain ⟨u0, hu0, hu0v⟩ := TcpLayerTopTimersPlan.unsent_total bR bM eR eM self6
    obtain rfl := ok_inj (hu0.symm.trans hu6)
    exact hu0v
  obtain ⟨⟨i27, tc2⟩, hi27, htail⟩ := bind_ok_inv htail; simp only [uncurry_apply_pair] at htail
  have hi27_f :
      (¬ TcpLayerTopTimersWaits.Waits self6 ∨ self6.incarnation.send.max ≠ self6.incarnation.send.una → i27 = seq.FAR) ∧
      (TcpLayerTopTimersWaits.Waits self6 ∧ self6.incarnation.send.max = self6.incarnation.send.una →
        (i27 = c.incarnation.timers.persist ∧ c.incarnation.timers.persist ≠ seq.FAR ∧ pl.text = 0#u64) ∨
        i27.val = min (now.val + TcpLayerTopTimersEmitRow.persistDelay self6) seq.FAR.val) ∧
      (tc2 = false → i27 = self6.incarnation.timers.persist ∧ tc1 = false) := by
    have hw := TcpLayerTopTimersWaits.waitsWith_iff hu6_val
    by_cases hclr : ¬ TcpLayerTopTimersWaits.Waits self6 ∨ self6.incarnation.send.max ≠ self6.incarnation.send.una
    · have hb : ((!TcpEffect.waitsWith self6 u6) || (self6.incarnation.send.max != self6.incarnation.send.una)) = true := by
        rcases hclr with h0 | hne
        · rw [(TcpLayerTopTimersWaits.waitsWith_false_iff hu6_val).mpr h0]; rfl
        · simp [hne]
      rw [ite_eq_left hb] at hi27
      split at hi27
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hi27)
        exact ⟨fun _ => rfl, fun h => by rcases hclr with h0 | hne <;> [exact absurd h.1 h0; exact absurd h.2 hne],
          fun hc => by cases hc⟩
      · rename_i hfar_p
        have hfp : self6.incarnation.timers.persist = seq.FAR := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hfar_p)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hi27)
        exact ⟨fun _ => hfp, fun h => by rcases hclr with h0 | hne <;> [exact absurd h.1 h0; exact absurd h.2 hne],
          fun ht => ⟨rfl, ht⟩⟩
    · have hpos : TcpLayerTopTimersWaits.Waits self6 ∧ self6.incarnation.send.max = self6.incarnation.send.una := by
        constructor
        · by_contra hc; exact hclr (Or.inl hc)
        · by_contra hc; exact hclr (Or.inr hc)
      have hb : ¬ (((!TcpEffect.waitsWith self6 u6) || (self6.incarnation.send.max != self6.incarnation.send.una)) = true) := by
        intro ht
        rcases Bool.or_eq_true_iff.mp ht with h1 | h2
        · rw [hw.mpr hpos.1] at h1; cases h1
        · exact (bne_iff_ne.mp h2) hpos.2
      rw [ite_eq_right hb] at hi27
      by_cases hpf : self6.incarnation.timers.persist = seq.FAR
      · simp only [hpf, ↓reduceIte] at hi27
        obtain ⟨d, hd, htail_p⟩ := bind_ok_inv hi27
        obtain ⟨d0, hd0, hd0v⟩ := TcpLayerTopTimersEmitRow.persist_ms_spec bR bM eR eM self6
        obtain rfl := ok_inj (hd0.symm.trans hd)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htail_p)
        refine ⟨fun hc => absurd hc hclr, fun _ => Or.inr ?_, fun hc => by cases hc⟩
        rw [TcpLayerTopTimersTickRow.u64_sat_add_val, hd0v]
      · simp only [hpf, ↓reduceIte] at hi27
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hi27)
        refine ⟨fun hc => absurd hc hclr, fun _ => Or.inl ?_, fun ht => ⟨rfl, ht⟩⟩
        rcases hpers_in with ⟨hp_eq, ht0⟩ | hfar6
        · exact ⟨hp_eq, by rw [hp_eq] at hpf; exact hpf, ht0⟩
        · exact absurd hfar6 hpf
  obtain ⟨self7, hs7, htail⟩ := bind_ok_inv htail
  let base7 : conn.Conn B E :=
    { self6 with incarnation := { self6.incarnation with timers := { self6.incarnation.timers with persist := i27 } } }
  have hs7_f :
      self7 = { self6 with incarnation := self7.incarnation } ∧
      self7.incarnation = { self6.incarnation with
        keep_alive_at := self7.incarnation.keep_alive_at,
        user_timeout_at := self7.incarnation.user_timeout_at,
        timers := self7.incarnation.timers } ∧
      self7.incarnation.timers.retransmit = self6.incarnation.timers.retransmit ∧
      self7.incarnation.timers.persist = i27 ∧
      self7.incarnation.timers.time_wait = self6.incarnation.timers.time_wait ∧
      self7.incarnation.timers.ack = self6.incarnation.timers.ack ∧
      (c.incarnation.idle = .Off →
        self7.incarnation.keep_alive_at = self6.incarnation.keep_alive_at ∧
        self7.incarnation.user_timeout_at = self6.incarnation.user_timeout_at ∧
        self7.incarnation.timers.idle = self6.incarnation.timers.idle ∧
        self7.incarnation.timers.wake = self6.incarnation.timers.wake) ∧
      (c.incarnation.idle = .On →
        self7.incarnation.keep_alive_at.val = keepAliveDeadline base7 ∧
        self7.incarnation.user_timeout_at.val = userTimeoutDeadline base7 ∧
        self7.incarnation.timers.idle.val = min self7.incarnation.keep_alive_at.val self7.incarnation.user_timeout_at.val ∧
        self7.incarnation.timers.wake.val = min self7.incarnation.timers.retransmit.val
          (min self7.incarnation.timers.ack.val (min self7.incarnation.timers.time_wait.val
            (min self7.incarnation.timers.persist.val self7.incarnation.timers.idle.val)))) := by
    cases idle with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs7
      obtain rfl := ok_inj hs7
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
      intro hon; rw [hon] at hidle_iff; cases hidle_iff
    | true =>
      simp only [↓reduceIte] at hs7
      obtain ⟨ka, ut, idl1, w1, harm, hidl_min, hw1, _, hka_dl, hut_dl⟩ :=
        TcpLayerTopHandshakeConnSpecs.arm_idle_spec bR bM eR eM base7
      obtain rfl := ok_inj (harm.symm.trans hs7)
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · intro hoff; rw [hoff] at hidle_iff; cases hidle_iff
      · intro _
        refine ⟨hka_dl, hut_dl (fun _ => hiss_una), hidl_min, ?_⟩
        rw [min5_perm]
        simpa [base7] using hw1
  obtain ⟨hs7_out, hs7_inc, hs7_tr, hs7_tp, hs7_ttw, hs7_ta, g_ioff, g_ion⟩ := hs7_f
  obtain ⟨self8, hs8, htail⟩ := bind_ok_inv htail
  have hs8_f :
      self8 = { self7 with incarnation := { self7.incarnation with timers := self8.incarnation.timers } } ∧
      self8.incarnation.timers.retransmit = self7.incarnation.timers.retransmit ∧
      self8.incarnation.timers.persist = self7.incarnation.timers.persist ∧
      self8.incarnation.timers.time_wait = self7.incarnation.timers.time_wait ∧
      self8.incarnation.timers.ack = self7.incarnation.timers.ack ∧
      self8.incarnation.timers.idle = self7.incarnation.timers.idle ∧
      ((c.incarnation.timers.wake.val =
          min c.incarnation.timers.retransmit.val (min c.incarnation.timers.ack.val
            (min c.incarnation.timers.time_wait.val (min c.incarnation.timers.persist.val c.incarnation.timers.idle.val)))) →
        self8.incarnation.timers.wake.val =
          min self8.incarnation.timers.retransmit.val (min self8.incarnation.timers.ack.val
            (min self8.incarnation.timers.time_wait.val (min self8.incarnation.timers.persist.val self8.incarnation.timers.idle.val)))) := by
    cases tc2 with
    | true =>
      simp only [↓reduceIte] at hs8
      obtain ⟨w, hw, hwv⟩ := TcpEffect.settle_exists self7.incarnation.timers
      obtain ⟨t1, ht1, hs8⟩ := bind_ok_inv hs8
      obtain rfl := ok_inj (hw.symm.trans ht1)
      obtain rfl := ok_inj hs8
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => by omega⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs8
      obtain rfl := ok_inj hs8
      have ⟨hp_eq, htc1⟩ := hi27_f.2.2 rfl
      have ⟨htm, hidle_f⟩ := htc_in htc1
      have hoff : c.incarnation.idle = .Off := by
        cases hi : c.incarnation.idle
        · rfl
        · rw [hi] at hidle_iff; rw [hidle_iff] at hidle_f; cases hidle_f
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun hw0 => ?_⟩
      have h7t : self7.incarnation.timers = c.incarnation.timers := by
        have hio := g_ioff hoff
        cases ht7 : self7.incarnation.timers
        cases htc : c.incarnation.timers
        simp only [ht7, htc] at hs7_tr hs7_tp hs7_ttw hs7_ta hio hp_eq htm
        rw [hs7_tr, hs7_tp, hs7_ttw, hs7_ta, hio.2.2.1, hio.2.2.2, hp_eq, htm]
      rw [h7t]; exact hw0
  obtain ⟨hs8_eq, hs8_tr, hs8_tp, hs8_ttw, hs8_ta, hs8_ti, hs8_tw⟩ := hs8_f
  obtain ⟨⟨self9, more_text⟩, hs9, htail⟩ := bind_ok_inv htail; simp only [uncurry_apply_pair] at htail
  have hs9_f : self9 = self8 ∧
      (0 < u6.val ∧ self6.incarnation.send.next = self6.incarnation.send.una → more_text = true) := by
    by_cases hu_gt : u6 > 0#u64
    · simp only [hu_gt, ↓reduceIte] at hs9
      obtain ⟨⟨n, b8⟩, hn, hs9⟩ := bind_ok_inv hs9; simp only [uncurry_apply_pair] at hs9
      have hn_eq : n = self8.settings.nagle := by
        cases hnag : self8.settings.nagle <;> rw [hnag] at hn <;> exact (Prod.mk.inj (ok_inj hn)).1.symm
      obtain ⟨b9, _, hs9⟩ := bind_ok_inv hs9
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs9)
      have hs8_id : ({ self8 with settings := { self8.settings with nagle := n } } : conn.Conn B E) = self8 := by
        rw [hn_eq]
      refine ⟨hs8_id, fun ⟨_, hnu⟩ => ?_⟩
      have hnu8 : self8.incarnation.send.next = self8.incarnation.send.una := by
        rw [hs8_eq, hs7_inc]; exact hnu
      simp [hnu8]
    · simp only [hu_gt, ↓reduceIte] at hs9
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs9)
      refine ⟨rfl, fun ⟨hp, _⟩ => ?_⟩
      have h0v : (0#u64).val = 0 := rfl
      have : ¬ 0 < u6.val := by simpa [TcpLayerTopTimersTickRow.uscalar_gt_iff, h0v] using hu_gt
      omega
  obtain ⟨hself9, hmt_true⟩ := hs9_f
  rw [hself9] at htail
  have hc1_def : c1 = TcpEffect.sentFinalRow self8 more_text := (ok_inj htail).symm
  have hc1_eq : c1 = { self8 with owes := c1.owes } ∧
      ((self8.incarnation.ack_owed = true ∨ TcpEffect.finUnsent self8 = true ∨
        self8.incarnation.resend ≠ conn.Resend.No ∨ self8.incarnation.keep_alive_owed = conn.KeepAlive.Owed ∨
        self8.reset ≠ conn.Reset.None ∨ self8.incarnation.send.next = self8.incarnation.send.iss ∨
        more_text = true) → c1.owes = self8.owes) := by
    subst hc1_def
    unfold TcpEffect.sentFinalRow
    split
    · rename_i hclr
      refine ⟨rfl, fun hcond => ?_⟩
      exfalso
      unfold TcpEffect.sentClearsOwes at hclr
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hclr
      obtain ⟨hmt, ⟨⟨⟨⟨⟨⟨hao, -⟩, hrs⟩, hka⟩, hrst⟩, hiss⟩, hfu⟩⟩ := hclr
      rcases hcond with h1 | h2 | h3 | h4 | h5 | h6 | h7
      · rw [h1] at hao; cases hao
      · rw [h2] at hfu; cases hfu
      · apply h3; revert hrs; cases self8.incarnation.resend <;> simp
      · rw [h4] at hka; cases hka
      · apply h5; revert hrst; cases self8.reset <;> simp
      · exact hiss h6
      · rw [h7] at hmt; cases hmt
    · exact ⟨rfl, fun _ => rfl⟩
  obtain ⟨hc1_s8, hc1_ow⟩ := hc1_eq
  have hc1_inc : c1.incarnation = self8.incarnation := by rw [hc1_s8]
  have hc1_outer : c1 = { self6 with incarnation := c1.incarnation, owes := c1.owes } := by
    rw [hc1_s8, hs8_eq, hs7_out]
  have hc1_inc6 : c1.incarnation = { self6.incarnation with
      keep_alive_at := c1.incarnation.keep_alive_at,
      user_timeout_at := c1.incarnation.user_timeout_at,
      timers := c1.incarnation.timers } := by
    rw [hc1_inc, hs8_eq, hs7_inc]
  have hka_eq1 : c1.incarnation.keep_alive_at = self7.incarnation.keep_alive_at := by rw [hc1_inc, hs8_eq]
  have hut_eq1 : c1.incarnation.user_timeout_at = self7.incarnation.user_timeout_at := by rw [hc1_inc, hs8_eq]
  have hti_eq1 : c1.incarnation.timers.idle = self7.incarnation.timers.idle := by rw [hc1_inc, hs8_ti]
  have htp_eq1 : c1.incarnation.timers.persist = i27 := by rw [hc1_inc, hs8_tp, hs7_tp]
  have hsb_eq1 : c1.send_buffer = self6.send_buffer := by rw [hc1_outer]
  have hsnd_eq1 : c1.incarnation.send = self6.incarnation.send := by rw [hc1_inc6]
  have hrtt_eq1 : c1.incarnation.rtt = self6.incarnation.rtt := by rw [hc1_inc6]
  refine ⟨hc1_outer, hc1_inc6,
    by rw [hc1_inc, hs8_tr, hs7_tr],
    by rw [hc1_inc, hs8_ttw, hs7_ttw],
    by rw [hc1_inc, hs8_ta, hs7_ta],
    ?_, ?_, ?_, fun hw0 => by rw [hc1_inc]; exact hs8_tw hw0, ?_⟩
  · have hu1 : TcpLayerTopTimersWaits.Waits c1 ↔ TcpLayerTopTimersWaits.Waits self6 := by
      unfold TcpLayerTopTimersWaits.Waits TcpEffect.finUnsent
      rw [hsb_eq1, hsnd_eq1]
    have hpd : TcpLayerTopTimersEmitRow.persistDelay c1 = TcpLayerTopTimersEmitRow.persistDelay self6 := by
      unfold TcpLayerTopTimersEmitRow.persistDelay; rw [hrtt_eq1, hsnd_eq1]
    rw [hu1, hsnd_eq1, htp_eq1, hpd]
    exact ⟨hi27_f.1, hi27_f.2.1⟩
  · intro hoff
    obtain ⟨o1, o2, o3, _⟩ := g_ioff hoff
    exact ⟨hka_eq1.trans o1, hut_eq1.trans o2, hti_eq1.trans o3⟩
  · intro hon
    obtain ⟨n1, n2, n3, _⟩ := g_ion hon
    have hka_dl : keepAliveDeadline base7 = keepAliveDeadline c1 := by
      unfold keepAliveDeadline conn.Conn.state conn.Conn.keep_alive_ms conn.Conn.keep_alive_owed
        conn.Conn.send conn.Conn.keep_alive_from conn.Conn.probes_unanswered conn.Conn.rtt
      rw [hc1_outer, hc1_inc6]
    have hut_dl : userTimeoutDeadline base7 = userTimeoutDeadline c1 := by
      have htr_c1 : c1.incarnation.timers.retransmit = self6.incarnation.timers.retransmit := by
        rw [hc1_inc, hs8_tr, hs7_tr]
      unfold userTimeoutDeadline conn.Conn.state conn.Conn.user_timeout_ms conn.Conn.probe_answered
        conn.Conn.send conn.Conn.retrans conn.Conn.keep_alive_ms conn.Conn.probes_unanswered
        conn.Conn.last_heard conn.Conn.keep_alive_from conn.Conn.rtt
        TcpEffect.undelivered TcpEffect.undeliveredSince TcpEffect.halfOpenPassive TcpEffect.inSynReceived TcpLayerReturnsToListen.returnsToListen
        TcpLayerReturnsToListen.openedPassive TcpLayerReturnsToListen.noFin TcpEffect.resendLeft
        TcpEffect.resendUntil
      rw [hc1_outer, hc1_inc6, htr_c1]
    exact ⟨hka_eq1 ▸ hka_dl ▸ n1, hut_eq1 ▸ hut_dl ▸ n2, by rw [hti_eq1, hka_eq1, hut_eq1]; exact n3⟩
  · intro hcond
    have hs8_ow : self8.owes = self6.owes := by rw [hs8_eq, hs7_out]
    rw [← hs8_ow]
    apply hc1_ow
    rcases hcond with h1 | h2 | h3 | h4 | h5 | h6 | h7
    · exact Or.inl (by rw [← hc1_inc]; exact h1)
    · exact Or.inr (Or.inl (by unfold TcpEffect.finUnsent at h2 ⊢; rw [← hc1_inc]; exact h2))
    · exact Or.inr (Or.inr (Or.inl (by rw [← hc1_inc]; exact h3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [← hc1_inc]; exact h4))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hc1_s8] at h5; exact h5)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [← hc1_inc]; exact h6))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hmt_true (by
        rw [hsb_eq1, hsnd_eq1, ← hu6_val] at h7; exact h7)))))))


end SentPostSpecInternal

end SentPostSpec

end TcpLayerTopTimersRowEmitResidual
