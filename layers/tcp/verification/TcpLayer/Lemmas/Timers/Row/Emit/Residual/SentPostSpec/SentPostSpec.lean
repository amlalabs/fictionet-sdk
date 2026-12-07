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
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareRowPayloadBound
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
open TcpLayerTopFrame (Part Fld Obs RowAgree Inc.appendOwn appendOwn_log appendOwn_entries
  appendOwn_proto NonOpenOf hostQuiet_kept)
open TcpLayerTopFrameHost (SlotStep slot_after slot_before
  active_before active_after recordId_eq)
open TcpLayerTopFrameHostRows (ChangedRows nextStart_ne_listen)
open TcpLayerTopRowsInvPlus (ReopenKept RecordsInv RowRecords RowsInvPlus TcpTopInvPlus
  recordsInv_after)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersBurstSent (PlanFacts SentCursor sent_cursor sent_retransmit_timer
  sent_retransmit_armed sent_retransmit_armed_of_finite_hold sent_established_fin_frame)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts rowSendMore emitCallsEvs
  AuxTraceChainOk prepare_row_origin_spec emit_row_exec_spec emit_row_wire_spec)
open TcpLayerTopTimersRowEmitInputs (emit_open_local_addr emit_open_source_sel_of_no_wildcard
  emit_locAddr_of_consistent emit_isn_non_first_syn emit_isn_seated_at_clock
  reopenOkUntimed_snoc_sent_opened emitAuxNil emitBaseKeptObs sentCore_four_not_tw
  reopenKept_of_emit rowPathCong_after_emit rowSackCong_after_emit)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

section SentPostSpec

/-- The zero-window probe mark of `sent` (RFC 9293 section 3.8.6.1, `sent_zwp`): a segment with
text and no SYN sent into a zero send window sets `probe_answered` to `No` (outside SYN-SENT,
where `COLD_TX` is set); any other segment keeps it. -/
def ProbeSent {B E : Type} (pl : output.Plan) (x y : conn.Conn B E) : Prop :=
  (¬ (x.incarnation.send.window = 0#u64 ∧ (pl.flags &&& arrive.SYN) = 0#u8 ∧ 0 < pl.text.val) →
    y.incarnation.probe_answered = x.incarnation.probe_answered) ∧
  (x.incarnation.send.window = 0#u64 →
    (match x.incarnation.state with | .Closed | .Listen | .SynSent => false | _ => true) = true →
    (pl.flags &&& arrive.SYN) = 0#u8 → 0 < pl.text.val →
    y.incarnation.probe_answered = conn.Answered.No)

/-- `ProbeSent` reads the window, state and mark of its first row and the mark of its second. -/
theorem probeSent_congr {B E : Type} {pl : output.Plan} {x y x' y' : conn.Conn B E}
    (h : ProbeSent pl x y) (hw : x'.incarnation.send.window = x.incarnation.send.window)
    (hst : (match x'.incarnation.state with | .Closed | .Listen | .SynSent => false | _ => true) =
      (match x.incarnation.state with | .Closed | .Listen | .SynSent => false | _ => true))
    (hpa : x'.incarnation.probe_answered = x.incarnation.probe_answered)
    (hpa' : y'.incarnation.probe_answered = y.incarnation.probe_answered) :
    ProbeSent pl x' y' := by
  unfold ProbeSent at h ⊢
  rw [hw, hst, hpa, hpa']
  exact h

/-- With no text, `ProbeSent` keeps the mark. -/
theorem probeSent_text0 {B E : Type} {pl : output.Plan} {x y : conn.Conn B E}
    (h0 : pl.text = 0#u64)
    (hpa : y.incarnation.probe_answered = x.incarnation.probe_answered) : ProbeSent pl x y := by
  have hv : pl.text.val = 0 := by rw [h0]; rfl
  exact ⟨fun _ => hpa, fun _ _ _ hp => absurd hp (by omega)⟩

/-- Exact post-state properties of `output.Conn.sent` beyond `SentCorePreserved` and `SentCursor`. -/
structure SentPost {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lwB : PoolProofs.Lawful bR bM)
    (c c1 : conn.Conn B E) (b : output.Built) (now end1 : U64) : Prop where
  cold_mask_sound : ColdMaskSound c1
  congestion_eq : c1.incarnation.congestion = c.incarnation.congestion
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
  ecn_reduced_eq : c1.incarnation.ecn.reduced_until = c.incarnation.ecn.reduced_until
  ecn_hold_le : c1.incarnation.ecn.timer_hold = true → c.incarnation.ecn.timer_hold = true
  ecn_hold_kept : c1.incarnation.ecn.timer_hold = c.incarnation.ecn.timer_hold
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
        | .SynReceived => if c.reopen.from_tw then { c.reopen with saved := none, from_tw := false } else c.reopen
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
    let u1 := c1.send_buffer.len.val - (c1.incarnation.send.next.val - c1.incarnation.send.una.val)
    (u1 = 0 ∨ c1.incarnation.send.max ≠ c1.incarnation.send.una → c1.incarnation.timers.persist = seq.FAR) ∧
    (0 < u1 ∧ c1.incarnation.send.max = c1.incarnation.send.una →
      (c1.incarnation.timers.persist = c.incarnation.timers.persist ∧ c.incarnation.timers.persist ≠ seq.FAR ∧
        b.plan.text = 0#u64) ∨
      c1.incarnation.timers.persist.val = min (now.val + TcpLayerTopTimersEmitRow.persistDelay c1) seq.FAR.val)
  idle_off : c.incarnation.idle = conn.Idle.Off →
    c1.incarnation.keep_alive_at = c.incarnation.keep_alive_at ∧
    c1.incarnation.user_timeout_at = c.incarnation.user_timeout_at ∧
    c1.incarnation.timers.idle = c.incarnation.timers.idle ∧
    c1.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧
    c1.incarnation.probes_unanswered = c.incarnation.probes_unanswered ∧
    c1.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
    c1.incarnation.outstanding_since = c.incarnation.outstanding_since
  idle_on : c.incarnation.idle = conn.Idle.On →
    c1.incarnation.keep_alive_at.val = keepAliveDeadline c1 ∧
    c1.incarnation.user_timeout_at.val = userTimeoutDeadline c1 ∧
    c1.incarnation.timers.idle.val = min c1.incarnation.keep_alive_at.val c1.incarnation.user_timeout_at.val ∧
    (c1.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∨ c1.incarnation.keep_alive_from = now) ∧
    (c1.incarnation.outstanding_since = c.incarnation.outstanding_since ∨ c1.incarnation.outstanding_since = now) ∧
    (c.settings.keep_alive_ms = seq.FAR → c1.incarnation.keep_alive_owed = conn.KeepAlive.No)
  probes_unanswered_eq : c1.incarnation.probes_unanswered =
    match c.incarnation.idle with
    | .On =>
      if b.plan.seq.val < c.incarnation.send.next.val ∧ b.plan.text = 0#u64 ∧
          (b.plan.flags &&& arrive.FIN) = 0#u8 then
        core.num.U8.saturating_add c.incarnation.probes_unanswered 1#u8
      else c.incarnation.probes_unanswered
    | .Off => c.incarnation.probes_unanswered
  keep_alive_from_eq : c1.incarnation.keep_alive_from =
    match c.incarnation.idle with
    | .On =>
      if b.plan.seq.val < c.incarnation.send.next.val ∧ b.plan.text = 0#u64 ∧
          (b.plan.flags &&& arrive.FIN) = 0#u8 then now
      else c.incarnation.keep_alive_from
    | .Off => c.incarnation.keep_alive_from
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
     c1.incarnation.send.fin ≠ conn.Fin.None ∨
     c1.incarnation.resend ≠ conn.Resend.No ∨
     c1.incarnation.keep_alive_owed = conn.KeepAlive.Owed ∨
     c1.reset ≠ conn.Reset.None ∨
     c1.incarnation.send.next = c1.incarnation.send.iss ∨
     (0 < c1.send_buffer.len.val - (c1.incarnation.send.next.val - c1.incarnation.send.una.val) ∧
       c1.incarnation.send.next = c1.incarnation.send.una)) →
    c1.owes = c.owes
  retransmit_kept_empty : end1 = b.plan.seq →
    c1.incarnation.timers.retransmit = c.incarnation.timers.retransmit

/-- Steps 7-9 tail of `output.Conn.sent` factored out to avoid re-elaborating the continuation. -/
private def sentTailExec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self6 : conn.Conn B E) (tc1 : Bool) (now : U64) (idle : Bool) : Result (conn.Conn B E) := do
  let unsent ← conn.Conn.unsent bR bM eR eM self6
  let (i27, timer_changed2) ←
    if (unsent = 0#u64) || (self6.incarnation.send.max != self6.incarnation.send.una) then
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
  let (f, b8) ← match self9.incarnation.send.fin with
    | conn.Fin.None => ok (conn.Fin.None, true)
    | conn.Fin.Queued => ok (conn.Fin.Queued, false)
    | conn.Fin.Sent _ => ok (self9.incarnation.send.fin, false)
  let (r9, b9) ← match self9.incarnation.resend with
    | conn.Resend.No => ok (conn.Resend.No, true)
    | conn.Resend.First => ok (conn.Resend.First, false)
    | conn.Resend.Lost => ok (conn.Resend.Lost, false)
  let (ka1, b10) ← match self9.incarnation.keep_alive_owed with
    | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
    | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
  let (r10, b11) ← match self9.reset with
    | conn.Reset.None => ok (conn.Reset.None, true)
    | conn.Reset.Owed _ _ _ _ _ _ _ => ok (self9.reset, false)
  if ((((((¬ self9.incarnation.ack_owed) && (¬ more_text)) && b8) && b9) &&
    (¬ b10)) && b11) && (self9.incarnation.send.next != self9.incarnation.send.iss) then
    ok { self9 with incarnation := { self9.incarnation with resend := r9, keep_alive_owed := ka1, send := { self9.incarnation.send with fin := f } }, owes := false, reset := r10 }
  else
    ok { self9 with incarnation := { self9.incarnation with resend := r9, keep_alive_owed := ka1, send := { self9.incarnation.send with fin := f } }, reset := r10 }

private theorem sent_cold_probe {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x y : conn.Conn B E) (pl : output.Plan) (prev_max end1 now : U64)
    (hcmsx : ColdMaskSound x)
    (hy : output.Conn.sent_cold bR bM eR eM x pl prev_max end1 now = ok y) :
    ProbeSent pl x y := by
  obtain ⟨y', hy', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp1, hp2⟩ :=
    TcpLayerTopTimersEmitSent.sent_cold_spec bR bM eR eM x pl prev_max end1 now hcmsx
  obtain rfl := ok_inj (hy.symm.trans hy')
  refine ⟨hp1, fun hw hst hs ht => hp2 hw hs ht ?_⟩
  have hct : coldTx x = true := by
    unfold coldTx
    simp [conn.Conn.send, conn.Conn.state, hw]
    exact Or.inl (Or.inl (Or.inr hst))
  exact hcmsx.1 hct

/-- Field preservation from `self5` to `s` across Step 6 of `output.Conn.sent`. -/
private def SentMidPres {B E : Type} (pl : output.Plan) (prev_max _end1 now : U64) (self5 s : conn.Conn B E) : Prop :=
  s.incarnation.state = self5.incarnation.state ∧ s.reopen = self5.reopen ∧
  s.incarnation.send = self5.incarnation.send ∧ s.incarnation.recv = self5.incarnation.recv ∧
  s.incarnation.agreed = self5.incarnation.agreed ∧ s.incarnation.congestion = self5.incarnation.congestion ∧
  s.incarnation.cc = self5.incarnation.cc ∧ s.incarnation.rtt = self5.incarnation.rtt ∧
  s.incarnation.ecn.ece_owed = self5.incarnation.ecn.ece_owed ∧
  s.incarnation.ecn.reduced_until = self5.incarnation.ecn.reduced_until ∧
  (s.incarnation.ecn.timer_hold = true → self5.incarnation.ecn.timer_hold = true) ∧
  s.incarnation.ecn.timer_hold = self5.incarnation.ecn.timer_hold ∧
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
  s.incarnation.outstanding_since = self5.incarnation.outstanding_since ∧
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
private def SentMidOut {B E : Type}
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

private theorem sent_post_finish {B E : Type}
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
            (fun h => by rw [noText] at h; exact absurd h.2.2 (by decide))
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
      fun ht => g11_le (h12 ▸ ht), h12.trans g11_kp,
      (congrArg conn.Timers.ack h13).trans g12, (congrArg conn.Timers.time_wait h13).trans g13,
      (congrArg conn.Timers.idle h13).trans g14, (congrArg conn.Timers.wake h13).trans g15,
      h14.trans g16, h16.trans g17, h17.trans g18, h18.trans g19, h19.trans g20, h20.trans g21,
      h21.trans g22, h22.trans g23, h23.trans g24, h24.trans g25, h25.trans g26, h26.trans g27,
      h27.trans g28, h28.trans g29, h29.trans g30, h30.trans g31, h31.trans g32,
      fun hu => by rw [h15]; exact g33 hu,
      fun hp => h32 (g34 hp),
      (fun hp => g35 (h33 hp)),
      by rw [coldHandoff]; exact midHandoff, cwrKept.trans midCwr,
      tsSent_congr midTs rfl rfl rfl tsKept.1 tsKept.2,
      probeSent_congr midPr rfl rfl rfl probeKept, probeAtSent_right midPat probeAtKept⟩,
    fun htc => ⟨h13.trans (htc_in htc).1, (htc_in htc).2⟩,
    by rw [h13]; exact hpers_in,
    fun he => (congrArg conn.Timers.retransmit h13).trans (hret_in he)⟩

/-- Standalone preservation of Steps 7-9 (`sentTailExec`) of `output.Conn.sent`. -/
private theorem sent_tail_preserves {B E : Type}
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
    ((c1.send_buffer.len.val - (c1.incarnation.send.next.val - c1.incarnation.send.una.val) = 0 ∨
        c1.incarnation.send.max ≠ c1.incarnation.send.una → c1.incarnation.timers.persist = seq.FAR) ∧
     (0 < c1.send_buffer.len.val - (c1.incarnation.send.next.val - c1.incarnation.send.una.val) ∧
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
    ((c1.incarnation.ack_owed = true ∨ c1.incarnation.send.fin ≠ conn.Fin.None ∨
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
      (u6.val = 0 ∨ self6.incarnation.send.max ≠ self6.incarnation.send.una → i27 = seq.FAR) ∧
      (0 < u6.val ∧ self6.incarnation.send.max = self6.incarnation.send.una →
        (i27 = c.incarnation.timers.persist ∧ c.incarnation.timers.persist ≠ seq.FAR ∧ pl.text = 0#u64) ∨
        i27.val = min (now.val + TcpLayerTopTimersEmitRow.persistDelay self6) seq.FAR.val) ∧
      (tc2 = false → i27 = self6.incarnation.timers.persist ∧ tc1 = false) := by
    by_cases hclr : u6.val = 0 ∨ self6.incarnation.send.max ≠ self6.incarnation.send.una
    · have hb : ((decide (u6 = 0#u64)) || (self6.incarnation.send.max != self6.incarnation.send.una)) = true := by
        rcases hclr with h0 | hne
        · have : u6 = 0#u64 := UScalar.eq_of_val_eq h0; simp [this]
        · simp [hne]
      rw [ite_eq_left hb] at hi27
      split at hi27
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hi27)
        exact ⟨fun _ => rfl, fun h => by rcases hclr with h0 | hne <;> [omega; exact absurd h.2 hne],
          fun hc => by cases hc⟩
      · rename_i hfar_p
        have hfp : self6.incarnation.timers.persist = seq.FAR := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hfar_p)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hi27)
        exact ⟨fun _ => hfp, fun h => by rcases hclr with h0 | hne <;> [omega; exact absurd h.2 hne],
          fun ht => ⟨rfl, ht⟩⟩
    · have hpos : 0 < u6.val ∧ self6.incarnation.send.max = self6.incarnation.send.una := by
        constructor
        · by_contra hc; exact hclr (Or.inl (by omega))
        · by_contra hc; exact hclr (Or.inr hc)
      have hb : ¬ (((decide (u6 = 0#u64)) || (self6.incarnation.send.max != self6.incarnation.send.una)) = true) := by
        intro ht
        rcases Bool.or_eq_true_iff.mp ht with h1 | h2
        · have h0 : u6 = 0#u64 := of_decide_eq_true h1; rw [h0] at hpos; exact Nat.lt_irrefl 0 hpos.1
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
  obtain ⟨⟨f9, b8⟩, hf9, htail⟩ := bind_ok_inv htail; simp only [uncurry_apply_pair] at htail
  have hf9_eq : f9 = self8.incarnation.send.fin ∧ (b8 = true ↔ self8.incarnation.send.fin = conn.Fin.None) := by
    cases h : self8.incarnation.send.fin <;> rw [h] at hf9 <;>
      obtain ⟨r1, r2⟩ := Prod.mk.inj (ok_inj hf9) <;> subst r1 r2 <;> simp
  obtain ⟨⟨r9, b9⟩, hr9, htail⟩ := bind_ok_inv htail; simp only [uncurry_apply_pair] at htail
  have hr9_eq : r9 = self8.incarnation.resend ∧ (b9 = true ↔ self8.incarnation.resend = conn.Resend.No) := by
    cases h : self8.incarnation.resend <;> rw [h] at hr9 <;>
      obtain ⟨r1, r2⟩ := Prod.mk.inj (ok_inj hr9) <;> subst r1 r2 <;> simp
  obtain ⟨⟨ka1, b10⟩, hka1, htail⟩ := bind_ok_inv htail; simp only [uncurry_apply_pair] at htail
  have hka1_eq : ka1 = self8.incarnation.keep_alive_owed ∧ (b10 = true ↔ self8.incarnation.keep_alive_owed = conn.KeepAlive.Owed) := by
    cases h : self8.incarnation.keep_alive_owed <;> rw [h] at hka1 <;>
      obtain ⟨r1, r2⟩ := Prod.mk.inj (ok_inj hka1) <;> subst r1 r2 <;> simp
  obtain ⟨⟨r10, b11⟩, hr10, htail⟩ := bind_ok_inv htail; simp only [uncurry_apply_pair] at htail
  have hr10_eq : r10 = self8.reset ∧ (b11 = true ↔ self8.reset = conn.Reset.None) := by
    cases h : self8.reset <;> rw [h] at hr10 <;>
      obtain ⟨r1, r2⟩ := Prod.mk.inj (ok_inj hr10) <;> subst r1 r2 <;> simp
  have hself8_id : ({ self8 with incarnation := { self8.incarnation with resend := r9, keep_alive_owed := ka1, send := { self8.incarnation.send with fin := f9 } }, reset := r10 } : conn.Conn B E) = self8 := by
    have hsnd_id : ({ self8.incarnation.send with fin := f9 } : conn.Sending) = self8.incarnation.send := by
      cases h : self8.incarnation.send; rw [h] at hf9_eq; simp only at hf9_eq; rw [hf9_eq.1]
    rw [hr9_eq.1, hka1_eq.1, hsnd_id, hr10_eq.1]
  have hc1_eq : c1 = { self8 with owes := c1.owes } ∧
      ((self8.incarnation.ack_owed = true ∨ self8.incarnation.send.fin ≠ conn.Fin.None ∨
        self8.incarnation.resend ≠ conn.Resend.No ∨ self8.incarnation.keep_alive_owed = conn.KeepAlive.Owed ∨
        self8.reset ≠ conn.Reset.None ∨ self8.incarnation.send.next = self8.incarnation.send.iss ∨
        more_text = true) → c1.owes = self8.owes) := by
    split at htail
    · rename_i hclr_ow
      obtain rfl := ok_inj htail
      have hbody : ({ self8 with incarnation := { self8.incarnation with resend := r9, keep_alive_owed := ka1, send := { self8.incarnation.send with fin := f9 } }, owes := false, reset := r10 } : conn.Conn B E) =
          { self8 with owes := false } :=
        congrArg (fun x : conn.Conn B E => { x with owes := false }) hself8_id
      refine ⟨by rw [hbody], fun hcond => ?_⟩
      exfalso
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hclr_ow
      rcases hcond with h1 | h2 | h3 | h4 | h5 | h6 | h7
      · rw [h1] at hclr_ow; cases hclr_ow.1.1.1.1.1.1
      · exact h2 (hf9_eq.2.mp hclr_ow.1.1.1.1.2)
      · exact h3 (hr9_eq.2.mp hclr_ow.1.1.1.2)
      · exact absurd (hka1_eq.2.mpr h4) (of_decide_eq_true hclr_ow.1.1.2)
      · exact h5 (hr10_eq.2.mp hclr_ow.1.2)
      · exact hclr_ow.2 h6
      · rw [h7] at hclr_ow; cases hclr_ow.1.1.1.1.1.2
    · obtain rfl := ok_inj htail
      rw [hself8_id]
      exact ⟨rfl, fun _ => rfl⟩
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
  · have hu1 : c1.send_buffer.len.val - (c1.incarnation.send.next.val - c1.incarnation.send.una.val) = u6.val := by
      rw [hsb_eq1, hsnd_eq1, hu6_val]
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
      unfold userTimeoutDeadline conn.Conn.state conn.Conn.user_timeout_ms conn.Conn.probe_answered
        conn.Conn.send conn.Conn.outstanding_since conn.Conn.keep_alive_ms conn.Conn.probes_unanswered
        conn.Conn.last_heard conn.Conn.keep_alive_from conn.Conn.rtt
      rw [hc1_outer, hc1_inc6]
    exact ⟨hka_eq1 ▸ hka_dl ▸ n1, hut_eq1 ▸ hut_dl ▸ n2, by rw [hti_eq1, hka_eq1, hut_eq1]; exact n3⟩
  · intro hcond
    have hs8_ow : self8.owes = self6.owes := by rw [hs8_eq, hs7_out]
    rw [← hs8_ow]
    apply hc1_ow
    rcases hcond with h1 | h2 | h3 | h4 | h5 | h6 | h7
    · exact Or.inl (by rw [← hc1_inc]; exact h1)
    · exact Or.inr (Or.inl (by rw [← hc1_inc]; exact h2))
    · exact Or.inr (Or.inr (Or.inl (by rw [← hc1_inc]; exact h3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [← hc1_inc]; exact h4))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hc1_s8] at h5; exact h5)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [← hc1_inc]; exact h6))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hmt_true (by
        rw [hsb_eq1, hsnd_eq1, ← hu6_val] at h7; exact h7)))))))

private theorem sentArm_preserves {B E : Type}
    (c self5 selfMid : conn.Conn B E) (pl : output.Plan) (end1 now rto : U64) (tc0 timerMid : Bool)
    (hcmsMid : ColdMaskSound selfMid)
    (hsMid : SentMidPres pl c.incarnation.send.max end1 now self5 selfMid)
    (htcMid : timerMid = false → selfMid.incarnation.timers = self5.incarnation.timers ∧ tc0 = false)
    (hpersMid : selfMid.incarnation.timers.persist = self5.incarnation.timers.persist ∧ pl.text = 0#u64 ∨
      selfMid.incarnation.timers.persist = seq.FAR)
    (hretMid : end1 = pl.seq → selfMid.incarnation.timers.retransmit = self5.incarnation.timers.retransmit) :
    let cp := TcpEffect.sentArmRow c self5 selfMid pl end1 now rto timerMid
    let tc_out := (TcpEffect.sentArmFields c self5 selfMid pl end1 now rto timerMid).timerChanged
    ColdMaskSound cp ∧
    SentMidPres pl c.incarnation.send.max end1 now self5 cp ∧
    (tc_out = false → cp.incarnation.timers = self5.incarnation.timers ∧ tc0 = false) ∧
    (cp.incarnation.timers.persist = self5.incarnation.timers.persist ∧ pl.text = 0#u64 ∨
      cp.incarnation.timers.persist = seq.FAR) ∧
    (end1 = pl.seq → cp.incarnation.timers.retransmit = self5.incarnation.timers.retransmit) := by
  let arm := TcpEffect.sentArmFields c self5 selfMid pl end1 now rto timerMid
  have hqf :
      arm.retrans.r2_syn_ms = selfMid.incarnation.retrans.r2_syn_ms ∧
      arm.retrans.probe_since = selfMid.incarnation.retrans.probe_since ∧
      arm.retrans.probe_at = selfMid.incarnation.retrans.probe_at ∧
      (arm.timerChanged = false → arm.retransAt = selfMid.incarnation.timers.retransmit ∧ timerMid = false) ∧
      (selfMid.incarnation.retrans.una_since.val ≤ now.val → arm.retrans.una_since.val ≤ now.val) ∧
      (end1 = pl.seq → arm.retransAt = selfMid.incarnation.timers.retransmit) ∧
      (arm.retrans.first_handoff = .None ∨ arm.retrans.first_handoff = selfMid.incarnation.retrans.first_handoff) := by
    dsimp only [arm]; unfold TcpEffect.sentArmFields
    by_cases hcond_q : ((end1 != pl.seq) && (decide (self5.incarnation.timers.retransmit = seq.FAR) ||
        decide (c.incarnation.send.max = self5.incarnation.send.una))) = true
    · simp only [hcond_q, ↓reduceIte]
      have huna_bnd : selfMid.incarnation.retrans.una_since.val ≤ now.val →
          (if c.incarnation.send.max = selfMid.incarnation.send.una then
            (if end1 > c.incarnation.send.max then now else selfMid.incarnation.retrans.una_since)
          else selfMid.incarnation.retrans.una_since).val ≤ now.val := by
        intro hprev
        split
        · split <;> [exact le_refl _; exact hprev]
        · exact hprev
      have hre : end1 = pl.seq → False := fun he => by simp [he] at hcond_q
      cases hfh : selfMid.incarnation.retrans.first_handoff with
      | None =>
        simp only [hfh, Bool.false_eq_true, ↓reduceIte]
        by_cases hc1 : ((decide (selfMid.incarnation.timers.retransmit = seq.FAR) || selfMid.incarnation.ecn.timer_hold) &&
            decide (c.incarnation.send.max = selfMid.incarnation.send.una)) = true <;>
          by_cases hc2 : ((decide (selfMid.incarnation.timers.retransmit = seq.FAR) && !selfMid.incarnation.ecn.timer_hold) ||
            decide (core.num.U64.saturating_add now rto > selfMid.incarnation.timers.retransmit)) = true <;>
          simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte] <;>
          refine ⟨True.intro, True.intro, True.intro, ?_, huna_bnd, fun he => (hre he).elim,
            Or.inr True.intro⟩ <;>
          first
          | exact fun h => ⟨True.intro, h⟩
          | exact fun h => nomatch h
      | Deferred =>
        simp only [hfh, ↓reduceIte]
        have keptOrCleared :
            (if end1 > c.incarnation.send.max then conn.FirstHandoff.None else conn.FirstHandoff.Deferred) = .None ∨
            (if end1 > c.incarnation.send.max then conn.FirstHandoff.None else conn.FirstHandoff.Deferred) = .Deferred := by
          split <;> [exact Or.inl rfl; exact Or.inr rfl]
        by_cases hc2 : ((decide (selfMid.incarnation.timers.retransmit = seq.FAR) && !selfMid.incarnation.ecn.timer_hold) ||
            decide ((if selfMid.incarnation.ecn.timer_hold then selfMid.incarnation.timers.retransmit else core.num.U64.saturating_add now rto) > selfMid.incarnation.timers.retransmit)) = true <;>
          simp only [hc2, Bool.false_eq_true, ↓reduceIte] <;>
          refine ⟨True.intro, True.intro, True.intro, ?_, huna_bnd, fun he => (hre he).elim,
            keptOrCleared⟩ <;>
          first
          | exact fun h => ⟨True.intro, h⟩
          | exact fun h => nomatch h
    · simp only [hcond_q, Bool.false_eq_true, ↓reduceIte]
      by_cases hcond_f : (((end1 != pl.seq) && decide (pl.seq = self5.incarnation.send.una)) && decide (pl.seq < c.incarnation.send.max)) = true
      · simp only [hcond_f, ↓reduceIte]
        have hre : end1 = pl.seq → False := fun he => by simp [he] at hcond_f
        by_cases hc : core.num.U64.saturating_add now rto > selfMid.incarnation.timers.retransmit
        · simp only [hc, ↓reduceIte]
          exact ⟨True.intro, True.intro, True.intro, (fun h => nomatch h), id, fun he => (hre he).elim, Or.inr True.intro⟩
        · simp only [hc, ↓reduceIte]
          exact ⟨True.intro, True.intro, True.intro, fun h => ⟨True.intro, h⟩, id, fun he => (hre he).elim, Or.inr True.intro⟩
      · simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
        exact ⟨True.intro, True.intro, True.intro, fun h => ⟨True.intro, h⟩, id, fun _ => True.intro, Or.inr True.intro⟩
  obtain ⟨hr2s, hps, hpat2, htc_arm, huna_le, hret_emp, rearmHandoff⟩ := hqf
  rcases hsMid with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11_le, g11_kp, g12, g13, g14, g15, g16,
    g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, g35, midHandoff, midCwr,
    midTs, midPr, midPat⟩
  refine ⟨TcpLayerTopTimersRowUnsent.sent_arm_preserves_cold_mask c self5 selfMid pl end1 now rto timerMid hcmsMid,
    ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11_le, g11_kp,
      g12, g13, g14, g15, hr2s.trans g16,
      g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32,
      fun hu => huna_le (g33 hu), fun hp => by dsimp only [TcpEffect.sentArmRow]; rw [hps]; exact g34 hp, g35,
      by
        dsimp only [TcpEffect.sentArmRow]
        rcases rearmHandoff with cleared | kept
        · exact Or.inl cleared
        · rw [kept]; exact midHandoff,
      midCwr, midTs, midPr, probeAtSent_right midPat hpat2⟩,
    fun h => ⟨by
      have ⟨hre, htb⟩ := htc_arm h
      have ht0 := (htcMid htb).1
      change { selfMid.incarnation.timers with retransmit := arm.retransAt } = self5.incarnation.timers
      rw [hre]; exact ht0, (htcMid (htc_arm h).2).2⟩,
    hpersMid,
    fun he => (hret_emp he).trans (hretMid he)⟩
private theorem sentRetrans_preserves {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c self5 self6_in : conn.Conn B E) (pl : output.Plan) (end1 now : U64) (tc0 tc_in : Bool)
    (hcms5 : ColdMaskSound self5)
    (hrun : TcpEffect.SentRetransRun iR iM eR eM c self5 pl end1 now tc0 self6_in tc_in) :
    ColdMaskSound self6_in ∧
    SentMidPres pl c.incarnation.send.max end1 now self5 self6_in ∧
    (tc_in = false → self6_in.incarnation.timers = self5.incarnation.timers ∧ tc0 = false) ∧
    (self6_in.incarnation.timers.persist = self5.incarnation.timers.persist ∧ pl.text = 0#u64 ∨
      self6_in.incarnation.timers.persist = seq.FAR) ∧
    (end1 = pl.seq → self6_in.incarnation.timers.retransmit = self5.incarnation.timers.retransmit) := by
  match hrun with
  | .skip hno =>
    have htxt0 : pl.text = 0#u64 := UScalar.eq_of_val_eq (by
      have h1 : ¬ (pl.text > 0#u64) := fun hg => by
        unfold TcpEffect.sentNeedsRetrans at hno
        simp [hg] at hno
      have h0v : (0#u64).val = 0 := rfl
      have : ¬ 0 < pl.text.val := by simpa [TcpLayerTopTimersTickRow.uscalar_gt_iff, h0v] using h1
      rw [h0v]; omega)
    exact ⟨hcms5,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, id, id, id, Or.inr rfl, by simp [sentCwrAfter, htxt0],
        tsSent_text0 htxt0 rfl rfl, probeSent_text0 htxt0 rfl, Or.inl rfl⟩,
      fun hb => ⟨rfl, hb⟩, Or.inl ⟨rfl, htxt0⟩, fun _ => rfl⟩
  | .empty _ htxt_ng _ =>
    have h0v : (0#u64).val = 0 := rfl
    have htxt0 : pl.text = 0#u64 := UScalar.eq_of_val_eq (by
      have : ¬ 0 < pl.text.val := by simpa [TcpLayerTopTimersTickRow.uscalar_gt_iff, h0v] using htxt_ng
      rw [h0v]; omega)
    have hmid : SentMidPres pl c.incarnation.send.max end1 now self5 self5 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, id, id, id, Or.inr rfl, by simp [sentCwrAfter, htxt0],
        tsSent_text0 htxt0 rfl rfl, probeSent_text0 htxt0 rfl, Or.inl rfl⟩
    exact sentArm_preserves c self5 self5 pl end1 now _ tc0 tc0 hcms5 hmid
      (fun hb => ⟨rfl, hb⟩) (Or.inl ⟨rfl, htxt0⟩) (fun _ => rfl)
  | .text_hot (largest := lfs) _ _ _ hnc =>
    let self5_lfs := TcpEffect.sentWithLargest self5 lfs
    let selfMid := TcpEffect.sentTextRow self5_lfs now
    let timerMid := TcpEffect.sentTextTimerChanged self5_lfs tc0
    have hnc_false : ((self5.incarnation.cold_mask &&& (conn.COLD_TX ||| conn.COLD_IW ||| conn.COLD_LIMITED)) != 0#u8) = false :=
      bne_eq_false_iff_eq.mpr hnc
    have cwrAfter := sent_text_cwr iR iM eR eM self5 self5_lfs pl c.incarnation.send.max end1 now lfs hcms5
      (by simp only [hnc_false, Bool.false_eq_true, ↓reduceIte]; rfl)
    have hnc' : ¬ ((self5.incarnation.cold_mask &&& (conn.COLD_TX ||| conn.COLD_IW ||| conn.COLD_LIMITED) != 0#u8) = true) := by
      simp [show (conn.COLD_TX ||| conn.COLD_IW ||| conn.COLD_LIMITED) = TcpEffect.sentColdPayloadMask from rfl, hnc]
    have hs6_ts : TsSent pl now self5 self5_lfs := by
      refine ⟨fun hon _ => ?_, fun _ => ⟨rfl, rfl⟩⟩
      have hct : coldTx self5 = true := by unfold coldTx; simp [hon]
      exact (hnc' (TcpLayerTopTimersBurstSent.textColdTail_of_tx _ (hcms5.1 hct)).1).elim
    have hs6_pr : ProbeSent pl self5 self5_lfs := by
      refine ⟨fun _ => rfl, fun hw hst _ _ => ?_⟩
      have hct : coldTx self5 = true := by
        unfold coldTx; simp [conn.Conn.send, conn.Conn.state, hw]; exact Or.inl (Or.inl (Or.inr hst))
      exact (hnc' (TcpLayerTopTimersBurstSent.textColdTail_of_tx _ (hcms5.1 hct)).1).elim
    have hpers : TcpEffect.sentTextPersist self5_lfs = seq.FAR ∧
        (timerMid = false → self5_lfs.incarnation.timers.persist = seq.FAR ∧ tc0 = false) := by
      dsimp only [timerMid]; unfold TcpEffect.sentTextPersist TcpEffect.sentTextTimerChanged
      by_cases hp : self5_lfs.incarnation.timers.persist != seq.FAR
      · simp only [hp, ↓reduceIte]; exact ⟨True.intro, fun h => nomatch h⟩
      · have hfp : self5_lfs.incarnation.timers.persist = seq.FAR := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hp)
        simp only [hp, Bool.false_eq_true, ↓reduceIte]; exact ⟨hfp, fun h => ⟨hfp, h⟩⟩
    have hmid : SentMidPres pl c.incarnation.send.max end1 now self5 selfMid :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, id, id, id, Or.inr rfl, cwrAfter, hs6_ts, hs6_pr, Or.inl rfl⟩
    exact sentArm_preserves c self5 selfMid pl end1 now _ tc0 timerMid hcms5 hmid
      (fun hb => ⟨by
        have ⟨hfp, _⟩ := hpers.2 hb
        change { self5_lfs.incarnation.timers with persist := TcpEffect.sentTextPersist self5_lfs } = self5.incarnation.timers
        rw [hpers.1, ← hfp], (hpers.2 hb).2⟩)
      (Or.inr hpers.1) (fun _ => rfl)
  | .text_cold (largest := lfs) (selfCold := self6_t) _ _ _ _ hs6_t =>
    let self5_lfs := TcpEffect.sentWithLargest self5 lfs
    let selfMid := TcpEffect.sentTextRow self6_t now
    let timerMid := TcpEffect.sentTextTimerChanged self6_t tc0
    have hcms5_lfs : ColdMaskSound self5_lfs := hcms5
    have cwrAfter : self6_t.incarnation.ecn.cwr_owed = sentCwrAfter self5 pl c.incarnation.send.max :=
      sent_cold_cwr iR iM eR eM (row := self5_lfs) (sent := self6_t) (plan := pl)
        (prevMax := c.incarnation.send.max) (endSeq := end1) (now := now) hcms5_lfs hs6_t
    have hs6_f := sent_cold_preserves iR iM eR eM self5_lfs self6_t pl c.incarnation.send.max end1 now hcms5_lfs hs6_t
    have hs6_ts := sent_cold_ts iR iM eR eM self5_lfs self6_t pl c.incarnation.send.max end1 now hcms5_lfs hs6_t
    have hs6_pr := sent_cold_probe iR iM eR eM self5_lfs self6_t pl c.incarnation.send.max end1 now hcms5_lfs hs6_t
    have hs6_pat := probeAtSent_of_cold
      (TcpLayerTopTimersEmitSent.sent_cold_probe_at iR iM eR eM self5_lfs self6_t pl c.incarnation.send.max end1 now hs6_t)
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18,
      k19, k20, k21, k22, k23, k24, k25, k26, k27, k28, k29, k30, k31, k32, k33, coldHandoff⟩ := hs6_f
    have hpers : TcpEffect.sentTextPersist self6_t = seq.FAR ∧
        (timerMid = false → self6_t.incarnation.timers.persist = seq.FAR ∧ tc0 = false) := by
      dsimp only [timerMid]; unfold TcpEffect.sentTextPersist TcpEffect.sentTextTimerChanged
      by_cases hp : self6_t.incarnation.timers.persist != seq.FAR
      · simp only [hp, ↓reduceIte]; exact ⟨True.intro, fun h => nomatch h⟩
      · have hfp : self6_t.incarnation.timers.persist = seq.FAR := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hp)
        simp only [hp, Bool.false_eq_true, ↓reduceIte]; exact ⟨hfp, fun h => ⟨hfp, h⟩⟩
    have ackKept : selfMid.incarnation.timers.ack = self5.incarnation.timers.ack := by
      change self6_t.incarnation.timers.ack = self5_lfs.incarnation.timers.ack
      exact congrArg conn.Timers.ack k13
    have timeWaitKept : selfMid.incarnation.timers.time_wait = self5.incarnation.timers.time_wait := by
      change self6_t.incarnation.timers.time_wait = self5_lfs.incarnation.timers.time_wait
      exact congrArg conn.Timers.time_wait k13
    have idleKept : selfMid.incarnation.timers.idle = self5.incarnation.timers.idle := by
      change self6_t.incarnation.timers.idle = self5_lfs.incarnation.timers.idle
      exact congrArg conn.Timers.idle k13
    have wakeKept : selfMid.incarnation.timers.wake = self5.incarnation.timers.wake := by
      change self6_t.incarnation.timers.wake = self5_lfs.incarnation.timers.wake
      exact congrArg conn.Timers.wake k13
    have retransmitKept : selfMid.incarnation.timers.retransmit = self5.incarnation.timers.retransmit := by
      change self6_t.incarnation.timers.retransmit = self5_lfs.incarnation.timers.retransmit
      exact congrArg conn.Timers.retransmit k13
    have hmid : SentMidPres pl c.incarnation.send.max end1 now self5 selfMid :=
      ⟨k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, fun ht => k12 ▸ ht, k12,
        ackKept, timeWaitKept, idleKept, wakeKept,
        k14, k16, k17, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27, k28, k29, k30, k31,
        fun hu => by rw [k15]; exact hu, k32, k33, Or.inr coldHandoff, cwrAfter, hs6_ts, hs6_pr, hs6_pat⟩
    exact sentArm_preserves c self5 selfMid pl end1 now _ tc0 timerMid k1 hmid
      (fun hb => ⟨by
        have ⟨hfp, _⟩ := hpers.2 hb
        change { self6_t.incarnation.timers with persist := TcpEffect.sentTextPersist self6_t } = self5.incarnation.timers
        rw [hpers.1, ← hfp]; exact k13, (hpers.2 hb).2⟩)
      (Or.inr hpers.1) (fun _ => retransmitKept)

private theorem sentTailExec_of_run {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {self7 out : conn.Conn B E} {now : U64} {idle tc2 : Bool}
    (htail : TcpEffect.SentTailRun bR bM eR eM self7 now idle tc2 out) :
    sentTailExec bR bM eR eM self7 tc2 now idle = ok out := by
  match htail with
  | .mk (unsent := unsent) (persistTimer := persistTimer)
      (timerChanged3 := timerChanged3) (moreText := moreText) (self8 := self8) (self9 := self9)
      (unsent_ok := unsent_ok) (persist_run := persist_run)
      (arm_idle_run := arm_idle_run) (settle_run := settle_run)
      (more_text_run := more_text_run) =>
    unfold sentTailExec
    rw [unsent_ok, bind_ok]
    have hp_step :
        (if (unsent = 0#u64) || (self7.incarnation.send.max != self7.incarnation.send.una) then
          if self7.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
          else ok (self7.incarnation.timers.persist, tc2)
        else
          if self7.incarnation.timers.persist = seq.FAR then do
            let i28 ← output.Conn.persist_ms bR bM eR eM self7
            ok (core.num.U64.saturating_add now i28, true)
          else ok (self7.incarnation.timers.persist, tc2)) = ok (persistTimer, timerChanged3) := by
      cases persist_run with
      | no_arm hna =>
        unfold TcpEffect.sentNeedsPersistArm TcpEffect.sentPersistNoArm TcpEffect.sentPersistNoArmChanged at *
        cases hc1 : decide (unsent = 0#u64) || (self7.incarnation.send.max != self7.incarnation.send.una) with
        | true =>
          by_cases hpf : self7.incarnation.timers.persist = seq.FAR
          · simp [hc1, hpf]
          · simp [hc1, bne_iff_ne.mpr hpf]
        | false =>
          have hpf : self7.incarnation.timers.persist ≠ seq.FAR := fun he => by simp [hc1, he] at hna
          simp [hc1, hpf]
      | arm hna hpms =>
        unfold TcpEffect.sentNeedsPersistArm at hna
        have hc1 : (decide (unsent = 0#u64) || (self7.incarnation.send.max != self7.incarnation.send.una)) = false := by
          cases hb : decide (unsent = 0#u64) || (self7.incarnation.send.max != self7.incarnation.send.una)
          · rfl
          · simp [hb] at hna
        have hpf : self7.incarnation.timers.persist = seq.FAR := by simpa [hc1] using hna
        simp only [hc1, Bool.false_eq_true, ↓reduceIte, hpf, hpms, bind_ok]
    rw [hp_step, bind_ok]
    simp only [uncurry_apply_pair]
    have ha_step :
        (if idle then
          alive.Conn.arm_idle bR bM eR eM
            { self7 with incarnation := { self7.incarnation with timers := { self7.incarnation.timers with persist := persistTimer } } }
        else
          ok { self7 with incarnation := { self7.incarnation with timers := { self7.incarnation.timers with persist := persistTimer } } }) =
        ok self8 := by
      cases arm_idle_run with
      | on hidle harm => simp only [hidle, ↓reduceIte]; exact harm
      | off hnot => simp only [hnot, Bool.false_eq_true, ↓reduceIte]
    rw [ha_step, bind_ok]
    have hs_step :
        (if timerChanged3 then do
          let t1 ← conn.Timers.settle self8.incarnation.timers
          ok { self8 with incarnation := { self8.incarnation with timers := t1 } }
        else ok self8) = ok self9 := by
      cases settle_run with
      | settle hch hsettle => simp only [hch, ↓reduceIte, hsettle, bind_ok]
      | unchanged hnot => simp only [hnot, Bool.false_eq_true, ↓reduceIte]
    rw [hs_step, bind_ok]
    have hm_step :
        (if unsent > 0#u64 then do
          let (n, b8) ← match self9.settings.nagle with
            | conn.Nagle.On => ok (conn.Nagle.On, false)
            | conn.Nagle.Off => ok (conn.Nagle.Off, true)
          let b9 ← seq.reached self9.incarnation.timers.persist self9.now
          ok ({ self9 with settings := { self9.settings with nagle := n } },
            (((unsent >= self9.incarnation.agreed.send_mss) || b8) ||
            (self9.incarnation.send.next = self9.incarnation.send.una)) || b9)
        else ok (self9, false)) = ok (self9, moreText) := by
      cases more_text_run with
      | has_unsent hpos hreached =>
        simp only [hpos, ↓reduceIte]
        cases hnag : self9.settings.nagle with
        | On =>
          have hrow : { self9 with settings.nagle := .On } = self9 := by rw [← hnag]
          simp [hnag, hreached, TcpEffect.sentMoreText, bind_ok, hrow]
        | Off =>
          have hrow : { self9 with settings.nagle := .Off } = self9 := by rw [← hnag]
          simp [hnag, hreached, TcpEffect.sentMoreText, bind_ok, hrow]
      | no_unsent hzero =>
        simp only [hzero, ↓reduceIte]
    rw [hm_step, bind_ok]
    simp only [uncurry_apply_pair]
    refine (congrArg (fun r => Aeneas.Std.bind r _)
      (?_ : _ = ok (self9.incarnation.send.fin, match self9.incarnation.send.fin with | .None => true | _ => false))).trans ?_
    · cases self9.incarnation.send.fin <;> rfl
    rw [bind_ok]; simp only [uncurry_apply_pair]
    refine (congrArg (fun r => Aeneas.Std.bind r _)
      (?_ : _ = ok (self9.incarnation.resend, match self9.incarnation.resend with | .No => true | _ => false))).trans ?_
    · cases self9.incarnation.resend <;> rfl
    rw [bind_ok]; simp only [uncurry_apply_pair]
    refine (congrArg (fun r => Aeneas.Std.bind r _)
      (?_ : _ = ok (self9.incarnation.keep_alive_owed, match self9.incarnation.keep_alive_owed with | .No => false | .Owed => true))).trans ?_
    · cases self9.incarnation.keep_alive_owed <;> rfl
    rw [bind_ok]; simp only [uncurry_apply_pair]
    refine (congrArg (fun r => Aeneas.Std.bind r _)
      (?_ : _ = ok (self9.reset, match self9.reset with | .None => true | _ => false))).trans ?_
    · cases self9.reset <;> rfl
    rw [bind_ok]; simp only [uncurry_apply_pair]
    simp only [TcpEffect.sentFinalRow, TcpEffect.sentClearsOwes, decide_not, Bool.decide_eq_true]
    exact (apply_ite ok _ _ _).symm

private theorem sent_cold_next_rtt_config {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x y : conn.Conn B E) (pl : output.Plan) (m0 e0 t0 : U64)
    (hsc : output.Conn.sent_cold bR bM eR eM x pl m0 e0 t0 = ok y) :
    y.next_rtt_config = x.next_rtt_config := by
  have htx : ∀ {x0 y0 : conn.Conn B E},
      TcpEffect.SentColdTxRun bR bM eR eM x0 pl m0 e0 t0 y0 →
      y0.next_rtt_config = x0.next_rtt_config := by
    intro x0 y0 hrun
    cases hrun with
    | @mk self1 self2 _ _ hzwp hecn _ _ =>
      have h1 : self1.next_rtt_config = x0.next_rtt_config := by
        cases hzwp with
        | open_win _ => rfl
        | probe _ hz =>
          rw [TcpEffect.sent_zwp_eq] at hz
          obtain rfl := ok_inj hz
          unfold TcpEffect.sentZwpRow
          split <;> rfl
      have h2 : self2.next_rtt_config = x0.next_rtt_config := by
        cases hecn with
        | keep _ => exact h1
        | clear_cwr _ hrcm =>
          obtain ⟨_, hr, -⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM _
          rw [hr] at hrcm
          obtain rfl := ok_inj hrcm
          exact h1
      exact h2
  cases (TcpEffect.sent_cold_effect bR bM eR eM x pl m0 e0 t0 y).mp hsc with
  | iw_only _ _ _ => rfl
  | iw_and_tx _ _ _ hrun => exact (htx hrun).trans rfl
  | no_iw _ _ hrun => exact (htx hrun).trans rfl

private theorem sent_next_rtt_config {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c1 : conn.Conn B E) (b : output.Built) (now : U64)
    (hrun : output.Conn.sent bR bM eR eM c b now = ok c1) :
    c1.next_rtt_config = c.next_rtt_config := by
  have hres : ∀ {x y : conn.Conn B E} {a d e : U64},
      output.Conn.resent bR bM eR eM x a d e = ok y →
      y.next_rtt_config = x.next_rtt_config := by
    intro x y a d e hr
    cases (TcpEffect.resent_effect bR bM eR eM x a d e y).mp hr <;> rfl
  match (TcpEffect.sent_effect bR bM eR eM c b now c1).mp hrun with
  | .mk (self1 := self1) (self2 := self2) (self3 := self3) (self4 := self4) (self5 := self5)
      (self6 := self6) (self7 := self7) resend_run idle_run end_run karn_run ack_run retrans_run
      syn_fin_cold_run tail_run =>
    have h1 : self1.next_rtt_config = c.next_rtt_config := by
      cases resend_run with
      | no_resend _ => rfl
      | waits _ _ _ => rfl
      | resent_text _ _ hr => exact hres hr
      | resent_empty _ _ _ hr => exact hres hr
    have h2 : self2.next_rtt_config = c.next_rtt_config := by
      cases idle_run with
      | on _ hi =>
        rw [TcpEffect.idle_sent_eq] at hi
        obtain rfl := ok_inj hi
        exact h1
      | off _ => exact h1
    have h3 : self3.next_rtt_config = c.next_rtt_config := by
      cases end_run with
      | plain _ _ => exact h2
      | syn_only _ _ _ _ _ => exact h2
      | with_fin _ _ _ hf _ _ =>
        rw [TcpLayerTopTimersEmitSent.after_fin_sent_spec] at hf
        obtain rfl := ok_inj hf
        exact h2
    have h4 : self4.next_rtt_config = c.next_rtt_config := by
      cases karn_run with
      | karn _ hk =>
        rw [TcpLayerTopTimersEmitSent.sent_karn_spec] at hk
        obtain rfl := ok_inj hk
        split
        · exact h3
        · split <;> exact h3
      | skip _ => exact h3
    have h5 : self5.next_rtt_config = c.next_rtt_config := by
      cases ack_run with
      | no_ack _ => exact h4
      | ack_syn _ _ ho =>
        rw [TcpLayerTopTimersBurstSent.offered_syn_fields bR bM eR eM _ _ _ ho]
        exact h4
      | ack _ _ ho =>
        rw [TcpLayerTopTimersBurstSent.offered_fields bR bM eR eM _ _ _ ho]
        exact h4
    have h6 : self6.next_rtt_config = c.next_rtt_config := by
      cases retrans_run with
      | skip _ => exact h5
      | empty _ _ _ => exact h5
      | text_hot _ _ _ _ => exact h5
      | text_cold _ _ _ _ hc =>
        exact (sent_cold_next_rtt_config bR bM eR eM _ _ _ _ _ _ hc).trans h5
    have h7 : self7.next_rtt_config = c.next_rtt_config := by
      cases syn_fin_cold_run with
      | skip _ => exact h6
      | cold _ _ _ hc =>
        exact (sent_cold_next_rtt_config bR bM eR eM _ _ _ _ _ _ hc).trans h6
    match tail_run with
    | .mk (self8 := self8) (self9 := self9) _ _ harm hsettle _ =>
      have h8 : self8.next_rtt_config = c.next_rtt_config := by
        cases harm with
        | off _ => exact h7
        | on _ ha =>
          obtain ⟨_, _, _, _, ha', -⟩ := TcpLayerTopHandshakeConnSpecs.arm_idle_spec bR bM eR eM _
          rw [ha'] at ha
          obtain rfl := ok_inj ha
          exact h7
      have h9 : self9.next_rtt_config = c.next_rtt_config := by
        cases hsettle with
        | unchanged _ => exact h8
        | settle _ _ => exact h8
      unfold TcpEffect.sentFinalRow
      split <;> exact h9

/-- **Complete post-state readback of `output.Conn.sent`** on a prepared row. -/
theorem sent_post_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (_lwE : PoolProofs.Lawful eR eM)
    (c c1 : conn.Conn B E) (b : output.Built) (len : Usize) (now : U64)
    (ready : PreparedRowReady bR bM eR eM c b len)
    (hcms : ColdMaskSound c)
    (hwf_rb : RingWf lwB c.recv_buffer)
    (hrx_sh : c.incarnation.agreed.receive_shift.val ≤ 14)
    (hedge_room : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hedge_1g : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824)
    (hedge_sh : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤
      65535 * 2 ^ c.incarnation.agreed.receive_shift.val)
    (hnxt_le : c.incarnation.recv.next.val ≤ c.incarnation.recv.edge.val)
    (hedge_lt : c.incarnation.recv.edge.val < seq.LIMIT.val - 1)
    (hka_off : c.settings.keep_alive_ms = seq.FAR → c.incarnation.keep_alive_owed = conn.KeepAlive.No)
    (hspan_txt : TcpLayerSegmentFin.PlanTextSpan c b.plan)
    (hrun : output.Conn.sent bR bM eR eM c b now = ok c1) :
    ∃ end1 : U64, SentCursor c b.plan c1 end1 ∧ SentPost lwB c c1 b now end1 := by
  obtain ⟨end0, hcur⟩ := sent_cursor bR bM eR eM now c c1 b hrun
  refine ⟨end0, hcur, ?_⟩
  -- Walk `output.Conn.sent` cleanly once, tracking every field in `SentPost`.
  have hlim_val : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hu64_max : U64.max = 18446744073709551615 := by simp [U64.max, UScalar.max, U64.numBits]
  have hfar_val : seq.FAR.val = 18446744073709551615 := seq.FAR_val
  obtain ⟨_, htot_le, hmax_le, _, _⟩ :=
    build_header_and_len bR bM eR eM c b.plan b ready.cold_tx_sound ready.tx_ok ready.built_ok
  have htxt65 : b.plan.text.val ≤ 65535 := by
    by_cases h0 : b.plan.text.val = 0
    · omega
    · have hp := Nat.pos_of_ne_zero h0
      have htv : (UScalar.cast .Usize b.plan.text).val = b.plan.text.val := by
        rw [UScalar.cast_val_eq]
        have h1 := (hspan_txt hp).1
        have h2 := (hspan_txt hp).2.1
        have h3 := c.send_buffer.len.hBounds
        exact Nat.mod_eq_of_lt (by omega)
      omega
  have hseq_le : b.plan.seq.val ≤ c.incarnation.send.max.val := ready.plan_facts.seq_le_max
  have hmax_lt : c.incarnation.send.max.val < seq.LIMIT.val := ready.max_lt
  match (TcpEffect.sent_effect bR bM eR eM c b now c1).mp hrun with
  | .mk (self1 := self1) (self2 := self2) (self3 := self3) (self4 := self4) (self5 := self5)
      (self6 := self6_in) (self7 := self6_fin) (endSeq := end1) (idle := idle)
      (timerChanged1 := tc0) (timerChanged2 := tc_in)
      (resend_run := hresend_run) (idle_run := hidle_run) (end_run := hend_run)
      (karn_run := hkarn_run) (ack_run := hack_run) (retrans_run := hretrans_run)
      (syn_fin_cold_run := hsyn_fin_run) (tail_run := htail_run) =>
    -- Step 1: resent / resend_waits
    have hres_f : ∀ c0, output.Conn.resent bR bM eR eM c b.plan.seq b.plan.text c.incarnation.send.max = ok c0 →
        ColdMaskSound c0 ∧ c0.incarnation.state = c.incarnation.state ∧ c0.incarnation.send = c.incarnation.send ∧
        c0.incarnation.recv = c.incarnation.recv ∧ c0.incarnation.agreed = c.incarnation.agreed ∧
        c0.incarnation.congestion = c.incarnation.congestion ∧ c0.incarnation.cc = c.incarnation.cc ∧
        c0.incarnation.ecn = c.incarnation.ecn ∧ c0.incarnation.rtt = c.incarnation.rtt ∧
        c0.incarnation.timers = c.incarnation.timers ∧ c0.incarnation.retrans = c.incarnation.retrans ∧
        c0.incarnation.idle = c.incarnation.idle ∧ c0.incarnation.ack_owed = c.incarnation.ack_owed ∧
        c0.incarnation.last_ack_sent = c.incarnation.last_ack_sent ∧
        c0.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧
        c0.incarnation.probes_unanswered = c.incarnation.probes_unanswered ∧
        c0.incarnation.probe_answered = c.incarnation.probe_answered ∧
        c0.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
        c0.incarnation.outstanding_since = c.incarnation.outstanding_since ∧
        c0.incarnation.keep_alive_at = c.incarnation.keep_alive_at ∧
        c0.incarnation.user_timeout_at = c.incarnation.user_timeout_at ∧
        (c0.incarnation.send_cold.ts_offset, c0.incarnation.send_cold.ts_bytes,
        c0.incarnation.send_cold.ts_bytes_at) =
        (c.incarnation.send_cold.ts_offset, c.incarnation.send_cold.ts_bytes,
        c.incarnation.send_cold.ts_bytes_at) ∧
        (c0.incarnation.send_cold.path_mss, c0.incarnation.send_cold.first_syn_ack) = (c.incarnation.send_cold.path_mss, c.incarnation.send_cold.first_syn_ack) ∧
        c0.settings = c.settings ∧ c0.owes = c.owes ∧ c0.reset = c.reset ∧
        c0.reopen = c.reopen ∧ c0.send_buffer = c.send_buffer ∧ c0.recv_buffer = c.recv_buffer := by
      intro c0 hc0
      obtain ⟨c0', hc0', h1, h2⟩ := TcpLayerTopTimersEmitSent.resent_spec bR bM eR eM c
        b.plan.seq b.plan.text c.incarnation.send.max (fun _ _ => by omega)
      obtain rfl := ok_inj (hc0'.symm.trans hc0)
      by_cases hsk : c.incarnation.send.max.val ≤ b.plan.seq.val ∨ b.plan.text = 0#u64
      · rw [h1 hsk]; exact ⟨hcms, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have hnsk : b.plan.seq.val < c.incarnation.send.max.val ∧ b.plan.text ≠ 0#u64 :=
          ⟨by omega, fun he => hsk (Or.inr he)⟩
        obtain ⟨_, _, _, _, hrf, hrnf⟩ := h2 hnsk
        by_cases hf : c.incarnation.resend = .First
        · rw [hrf hf]; exact ⟨hcms, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · rw [hrnf hf]; exact ⟨hcms, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hs1_f : ColdMaskSound self1 ∧
        self1.incarnation.state = c.incarnation.state ∧
        self1.incarnation.send = c.incarnation.send ∧
        self1.incarnation.recv = c.incarnation.recv ∧
        self1.incarnation.agreed = c.incarnation.agreed ∧
        self1.incarnation.congestion = c.incarnation.congestion ∧
        self1.incarnation.cc = c.incarnation.cc ∧
        self1.incarnation.ecn = c.incarnation.ecn ∧
        self1.incarnation.rtt = c.incarnation.rtt ∧
        self1.incarnation.timers = c.incarnation.timers ∧
        self1.incarnation.retrans = c.incarnation.retrans ∧
        self1.incarnation.idle = c.incarnation.idle ∧
        self1.incarnation.ack_owed = c.incarnation.ack_owed ∧
        self1.incarnation.last_ack_sent = c.incarnation.last_ack_sent ∧
        self1.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧
        self1.incarnation.probes_unanswered = c.incarnation.probes_unanswered ∧
        self1.incarnation.probe_answered = c.incarnation.probe_answered ∧
        self1.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
        self1.incarnation.outstanding_since = c.incarnation.outstanding_since ∧
        self1.incarnation.keep_alive_at = c.incarnation.keep_alive_at ∧
        self1.incarnation.user_timeout_at = c.incarnation.user_timeout_at ∧
        (self1.incarnation.send_cold.ts_offset, self1.incarnation.send_cold.ts_bytes,
          self1.incarnation.send_cold.ts_bytes_at) =
          (c.incarnation.send_cold.ts_offset, c.incarnation.send_cold.ts_bytes,
          c.incarnation.send_cold.ts_bytes_at) ∧
        (self1.incarnation.send_cold.path_mss, self1.incarnation.send_cold.first_syn_ack) = (c.incarnation.send_cold.path_mss, c.incarnation.send_cold.first_syn_ack) ∧
        self1.settings = c.settings ∧
        self1.owes = c.owes ∧
        self1.reset = c.reset ∧
        self1.reopen = c.reopen ∧
        self1.send_buffer = c.send_buffer ∧
        self1.recv_buffer = c.recv_buffer := by
      cases hresend_run with
      | no_resend _ | waits _ _ _ =>
        exact ⟨hcms, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | resent_text _ _ hc0 | resent_empty _ _ _ hc0 =>
        exact hres_f self1 hc0
    obtain ⟨hcms1, hs1_st, hs1_snd, hs1_rcv, hs1_ag, hs1_cg, hs1_cc, hs1_ecn, hs1_rtt,
      hs1_tm, hs1_ret, hs1_idl, hs1_ao, hs1_las, hs1_kao, hs1_pu, hs1_pa, hs1_kaf, hs1_os,
      hs1_kaa, hs1_uta, hs1_tso, hs1_pm, hs1_set, hs1_ow, hs1_rst, hs1_reop, hs1_sb, hs1_rb⟩ := hs1_f
    -- Step 2: idle_on + idle_sent
    have hidle_iff : idle = (match c.incarnation.idle with | .On => true | .Off => false) := by
      have hidle_on : alive.Conn.idle_on bR bM eR eM self1 = ok idle := by
        cases hidle_run with
        | on h _ => exact h
        | off h => exact h
      simp only [TcpLayerIdleOn.idle_on_eq, TcpLayerIdleOn.idleOn] at hidle_on
      rw [hs1_idl] at hidle_on
      cases hi : c.incarnation.idle <;> rw [hi] at hidle_on <;> exact (ok_inj hidle_on).symm
    have hs2_f : ColdMaskSound self2 ∧
        self2.incarnation.state = c.incarnation.state ∧
        self2.incarnation.send = c.incarnation.send ∧
        self2.incarnation.recv = c.incarnation.recv ∧
        self2.incarnation.agreed = c.incarnation.agreed ∧
        self2.incarnation.congestion = c.incarnation.congestion ∧
        self2.incarnation.cc = c.incarnation.cc ∧
        self2.incarnation.ecn = c.incarnation.ecn ∧
        self2.incarnation.rtt = c.incarnation.rtt ∧
        self2.incarnation.timers = c.incarnation.timers ∧
        self2.incarnation.retrans = c.incarnation.retrans ∧
        self2.incarnation.idle = c.incarnation.idle ∧
        self2.incarnation.ack_owed = c.incarnation.ack_owed ∧
        self2.incarnation.last_ack_sent = c.incarnation.last_ack_sent ∧
        self2.incarnation.probe_answered = c.incarnation.probe_answered ∧
        self2.incarnation.keep_alive_at = c.incarnation.keep_alive_at ∧
        self2.incarnation.user_timeout_at = c.incarnation.user_timeout_at ∧
        (self2.incarnation.send_cold.ts_offset, self2.incarnation.send_cold.ts_bytes,
          self2.incarnation.send_cold.ts_bytes_at) =
          (c.incarnation.send_cold.ts_offset, c.incarnation.send_cold.ts_bytes,
          c.incarnation.send_cold.ts_bytes_at) ∧
        (self2.incarnation.send_cold.path_mss, self2.incarnation.send_cold.first_syn_ack) = (c.incarnation.send_cold.path_mss, c.incarnation.send_cold.first_syn_ack) ∧
        self2.settings = c.settings ∧
        self2.owes = c.owes ∧
        self2.reset = c.reset ∧
        self2.reopen = c.reopen ∧
        self2.send_buffer = c.send_buffer ∧
        self2.recv_buffer = c.recv_buffer ∧
        (c.incarnation.idle = .Off →
          self2.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧
          self2.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
          self2.incarnation.outstanding_since = c.incarnation.outstanding_since) ∧
        (self2.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∨ self2.incarnation.keep_alive_from = now) ∧
        (self2.incarnation.outstanding_since = c.incarnation.outstanding_since ∨ self2.incarnation.outstanding_since = now) ∧
        (c.settings.keep_alive_ms = seq.FAR → self2.incarnation.keep_alive_owed = conn.KeepAlive.No) ∧
        (c.incarnation.keep_alive_owed = conn.KeepAlive.No → self2.incarnation.keep_alive_owed = conn.KeepAlive.No) ∧
        (self2.incarnation.probes_unanswered =
          match c.incarnation.idle with
          | .On =>
            if b.plan.seq.val < c.incarnation.send.next.val ∧ b.plan.text = 0#u64 ∧
                (b.plan.flags &&& arrive.FIN) = 0#u8 then
              core.num.U8.saturating_add c.incarnation.probes_unanswered 1#u8
            else c.incarnation.probes_unanswered
          | .Off => c.incarnation.probes_unanswered) ∧
        self2.incarnation.keep_alive_from =
          match c.incarnation.idle with
          | .On =>
            if b.plan.seq.val < c.incarnation.send.next.val ∧ b.plan.text = 0#u64 ∧
                (b.plan.flags &&& arrive.FIN) = 0#u8 then now
            else c.incarnation.keep_alive_from
          | .Off => c.incarnation.keep_alive_from := by
      cases hidle_run with
      | off _ =>
        refine ⟨hcms1, hs1_st, hs1_snd, hs1_rcv, hs1_ag, hs1_cg, hs1_cc, hs1_ecn, hs1_rtt, hs1_tm,
          hs1_ret, hs1_idl, hs1_ao, hs1_las, hs1_pa, hs1_kaa, hs1_uta, hs1_tso, hs1_pm, hs1_set,
          hs1_ow, hs1_rst, hs1_reop, hs1_sb, hs1_rb,
          fun _ => ⟨hs1_kao, hs1_kaf, hs1_os⟩,
          Or.inl hs1_kaf, Or.inl hs1_os, fun hfar => hs1_kao.trans (hka_off hfar), fun hno => hs1_kao.trans hno, ?_⟩
        have off : c.incarnation.idle = .Off := by
          cases mode : c.incarnation.idle
          · rfl
          · rw [mode] at hidle_iff
            cases hidle_iff
        exact ⟨by rwa [off], by rw [off]; exact hs1_kaf⟩
      | on _ hs2 =>
        rw [TcpEffect.idle_sent_eq] at hs2
        obtain rfl := ok_inj hs2
        refine ⟨⟨fun hct => hcms1.1 hct, fun hcr => hcms1.2 hcr⟩, hs1_st, hs1_snd, hs1_rcv, hs1_ag,
          hs1_cg, hs1_cc, hs1_ecn, hs1_rtt, hs1_tm, hs1_ret, hs1_idl, hs1_ao, hs1_las, hs1_pa,
          hs1_kaa, hs1_uta, hs1_tso, hs1_pm, hs1_set, hs1_ow, hs1_rst, hs1_reop, hs1_sb, hs1_rb,
          (fun hoff => by rw [hoff] at hidle_iff; cases hidle_iff), ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only; split; exact Or.inr rfl; exact Or.inl hs1_kaf
        · dsimp only; split; exact Or.inr rfl; exact Or.inl hs1_os
        · intro hfar; dsimp only; split; rfl; exact hs1_kao.trans (hka_off hfar)
        · intro hno; dsimp only; split; rfl; exact hs1_kao.trans hno
        · have on : c.incarnation.idle = .On := by
            cases mode : c.incarnation.idle
            · rw [mode] at hidle_iff
              cases hidle_iff
            · rfl
          refine ⟨?_, ?_⟩
          · dsimp only
            simp only [on, hs1_snd, hs1_pu, decide_eq_true_eq]
          · dsimp only
            simp only [on, hs1_snd, hs1_kaf, decide_eq_true_eq]
    obtain ⟨hcms2, hs2_st, hs2_snd, hs2_rcv, hs2_ag, hs2_cg, hs2_cc, hs2_ecn, hs2_rtt, hs2_tm,
      hs2_ret, hs2_idl, hs2_ao, hs2_las, hs2_pa, hs2_kaa, hs2_uta, hs2_tso, hs2_pm, hs2_set,
      hs2_ow, hs2_rst, hs2_reop, hs2_sb, hs2_rb, hs2_ioff, hs2_kaf, hs2_os, hs2_ka_far, hs2_ka_no, hs2_pu, hs2_kafe⟩ := hs2_f
    -- Step 3: end1 + after_fin_sent
    set syn_fin : U8 := b.plan.flags &&& (arrive.SYN ||| arrive.FIN)
    have hend1_eq : end1 = end0 := by
      apply UScalar.eq_of_val_eq
      rw [hcur.end_val]
      have hfb : ∀ b : Bool, (core.convert.num.FromU64Bool.from b).val = if b = true then 1 else 0 := by
        intro b; cases b <;> rfl
      cases hend_run with
      | plain hsf0 he =>
        have hv := add_ok b.plan.seq b.plan.text end1 he
        have hs0 : ((syn_fin &&& arrive.SYN) != 0#u8) = false := by
          rw [show syn_fin = 0#u8 from hsf0]; rewrite [arrive.SYN_eq]; decide
        have hf0 : ((syn_fin &&& arrive.FIN) != 0#u8) = false := by
          rw [show syn_fin = 0#u8 from hsf0]; rewrite [arrive.FIN_eq]; decide
        change end1.val = b.plan.seq.val + b.plan.text.val +
          (if ((syn_fin &&& arrive.SYN) != 0#u8) = true then 1 else 0) +
          (if ((syn_fin &&& arrive.FIN) != 0#u8) = true then 1 else 0)
        rw [hs0, hf0, hv]; simp
      | syn_only _ _ he1 he2 he3 | with_fin _ _ he1 _ he2 he3 =>
        have hv1 := add_ok b.plan.seq b.plan.text _ he1
        have hv2 := add_ok _ _ _ he2
        have hv3 := add_ok _ _ end1 he3
        rw [hv3, hv2, hv1]
        unfold TcpEffect.sentHasSyn TcpEffect.sentHasFin TcpEffect.sentSynFin
        rw [hfb, hfb]
    have hs3_f : ColdMaskSound self3 ∧
        self3.incarnation.send.fin =
          (if ((syn_fin &&& arrive.FIN) != 0#u8) then
            conn.Fin.Sent (UScalar.mk (BitVec.ofNat 64 (b.plan.seq.val + b.plan.text.val)))
          else c.incarnation.send.fin) ∧
        self3.incarnation.state =
          (if ((syn_fin &&& arrive.FIN) != 0#u8) then
            match c.incarnation.state with
            | .SynReceived | .Established => .FinWait1
            | .CloseWait => .LastAck
            | s => s
          else c.incarnation.state) ∧
        self3.reopen =
          (if ((syn_fin &&& arrive.FIN) != 0#u8) then
            match c.incarnation.state with
            | .SynReceived => if c.reopen.from_tw then { c.reopen with saved := none, from_tw := false } else c.reopen
            | _ => c.reopen
          else c.reopen) ∧
        self3.incarnation.send.iss = c.incarnation.send.iss ∧
        self3.incarnation.send.una = c.incarnation.send.una ∧
        self3.incarnation.send.next = c.incarnation.send.next ∧
        self3.incarnation.send.max = c.incarnation.send.max ∧
        self3.incarnation.send.window = c.incarnation.send.window ∧
        self3.incarnation.recv = c.incarnation.recv ∧
        self3.incarnation.agreed = c.incarnation.agreed ∧
        self3.incarnation.congestion = c.incarnation.congestion ∧
        self3.incarnation.cc = c.incarnation.cc ∧
        self3.incarnation.ecn = c.incarnation.ecn ∧
        self3.incarnation.rtt = c.incarnation.rtt ∧
        self3.incarnation.timers = c.incarnation.timers ∧
        self3.incarnation.retrans = c.incarnation.retrans ∧
        self3.incarnation.idle = c.incarnation.idle ∧
        self3.incarnation.ack_owed = c.incarnation.ack_owed ∧
        self3.incarnation.last_ack_sent = c.incarnation.last_ack_sent ∧
        self3.incarnation.probe_answered = c.incarnation.probe_answered ∧
        self3.incarnation.keep_alive_owed = self2.incarnation.keep_alive_owed ∧
        self3.incarnation.probes_unanswered = self2.incarnation.probes_unanswered ∧
        self3.incarnation.keep_alive_from = self2.incarnation.keep_alive_from ∧
        self3.incarnation.outstanding_since = self2.incarnation.outstanding_since ∧
        self3.incarnation.keep_alive_at = c.incarnation.keep_alive_at ∧
        self3.incarnation.user_timeout_at = c.incarnation.user_timeout_at ∧
        (self3.incarnation.send_cold.ts_offset, self3.incarnation.send_cold.ts_bytes,
          self3.incarnation.send_cold.ts_bytes_at) =
          (c.incarnation.send_cold.ts_offset, c.incarnation.send_cold.ts_bytes,
          c.incarnation.send_cold.ts_bytes_at) ∧
        (self3.incarnation.send_cold.path_mss, self3.incarnation.send_cold.first_syn_ack) = (c.incarnation.send_cold.path_mss, c.incarnation.send_cold.first_syn_ack) ∧
        self3.settings = c.settings ∧
        self3.owes = c.owes ∧
        self3.reset = c.reset ∧
        self3.send_buffer = c.send_buffer ∧
        self3.recv_buffer = c.recv_buffer := by
      cases hend_run with
      | plain hsf0 _ =>
        have hfb : ((syn_fin &&& arrive.FIN) != 0#u8) = false := by
          rw [show syn_fin = 0#u8 from hsf0]; rewrite [arrive.FIN_eq]; decide
        simp only [hfb, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hcms2, by rw [hs2_snd], hs2_st, hs2_reop, by rw [hs2_snd], by rw [hs2_snd],
          by rw [hs2_snd], by rw [hs2_snd], by rw [hs2_snd], hs2_rcv, hs2_ag, hs2_cg, hs2_cc,
          hs2_ecn, hs2_rtt, hs2_tm, hs2_ret, hs2_idl, hs2_ao, hs2_las, hs2_pa, True.intro, True.intro, True.intro, True.intro,
          hs2_kaa, hs2_uta, hs2_tso, hs2_pm, hs2_set, hs2_ow, hs2_rst, hs2_sb, hs2_rb⟩
      | syn_only _ hfn _ _ _ =>
        have hff : ((syn_fin &&& arrive.FIN) != 0#u8) = false := by
          cases hb : ((syn_fin &&& arrive.FIN) != 0#u8)
          · rfl
          · unfold TcpEffect.sentHasFin TcpEffect.sentSynFin at hfn; rw [hb] at hfn; cases hfn
        simp only [hff, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hcms2, by rw [hs2_snd], hs2_st, hs2_reop, by rw [hs2_snd], by rw [hs2_snd],
          by rw [hs2_snd], by rw [hs2_snd], by rw [hs2_snd], hs2_rcv, hs2_ag, hs2_cg, hs2_cc,
          hs2_ecn, hs2_rtt, hs2_tm, hs2_ret, hs2_idl, hs2_ao, hs2_las, hs2_pa, True.intro, True.intro, True.intro, True.intro,
          hs2_kaa, hs2_uta, hs2_tso, hs2_pm, hs2_set, hs2_ow, hs2_rst, hs2_sb, hs2_rb⟩
      | @with_fin i3 _ _ _ _ hfn hi3 hs4 _ _ =>
        have hfin : ((syn_fin &&& arrive.FIN) != 0#u8) = true := by
          cases hb : ((syn_fin &&& arrive.FIN) != 0#u8)
          · unfold TcpEffect.sentHasFin TcpEffect.sentSynFin at hfn
            rw [hb] at hfn; exact absurd rfl hfn
          · rfl
        simp only [hfin, ↓reduceIte]
        have hi3_eq : i3 = UScalar.mk (ty := .U64) (BitVec.ofNat 64 (b.plan.seq.val + b.plan.text.val)) := by
          apply UScalar.eq_of_val_eq
          have hv : i3.val = b.plan.seq.val + b.plan.text.val := add_ok b.plan.seq b.plan.text i3 hi3
          have hlt : b.plan.seq.val + b.plan.text.val < 2 ^ 64 := by
            have := i3.hBounds; simp [UScalarTy.numBits] at this; omega
          change i3.val = (BitVec.ofNat 64 (b.plan.seq.val + b.plan.text.val)).toNat
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
          exact hv
        rw [TcpLayerTopTimersEmitSent.after_fin_sent_spec] at hs4
        obtain rfl := ok_inj hs4
        refine ⟨?_, by dsimp only; rw [hi3_eq],
          by dsimp only; rw [hs2_st]; cases c.incarnation.state <;> rfl,
          by dsimp only; rw [hs2_st, hs2_reop]; cases c.incarnation.state <;> rfl,
          by dsimp only; rw [hs2_snd], by dsimp only; rw [hs2_snd], by dsimp only; rw [hs2_snd],
          by dsimp only; rw [hs2_snd], by dsimp only; rw [hs2_snd], hs2_rcv, hs2_ag, hs2_cg, hs2_cc,
          hs2_ecn, hs2_rtt, hs2_tm, hs2_ret, hs2_idl, hs2_ao, hs2_las, hs2_pa, rfl, rfl, rfl, rfl,
          hs2_kaa, hs2_uta, hs2_tso, hs2_pm, hs2_set, hs2_ow, hs2_rst, hs2_sb, hs2_rb⟩
        constructor
        · intro hct; apply hcms2.1
          unfold coldTx conn.Conn.state at hct ⊢
          dsimp only at hct ⊢
          cases hst : self2.incarnation.state <;> simp only [hst] at hct ⊢ <;> exact hct
        · intro hcr; apply hcms2.2
          cases htw : self2.reopen.from_tw
          · unfold coldRx at hcr ⊢; dsimp only at hcr ⊢
            cases hst : self2.incarnation.state <;> simp only [hst, htw, Bool.false_eq_true, ↓reduceIte] at hcr ⊢ <;> exact hcr
          · unfold coldRx; simp [htw]
    obtain ⟨hcms3, hs3_fin, hs3_st, hs3_reop, hs3_iss, hs3_una, hs3_nxt, hs3_max, hs3_win,
      hs3_rcv, hs3_ag, hs3_cg, hs3_cc, hs3_ecn, hs3_rtt, hs3_tm, hs3_ret, hs3_idl, hs3_ao, hs3_las,
      hs3_pa, hs3_kao, hs3_pu, hs3_kaf, hs3_os, hs3_kaa, hs3_uta, hs3_tso, hs3_pm, hs3_set,
      hs3_ow, hs3_rst, hs3_sb, hs3_rb⟩ := hs3_f
    -- Step 4: sent_karn
    have hs4_f : ColdMaskSound self4 ∧
        self4.incarnation.send = self3.incarnation.send ∧
        self4.incarnation.state = self3.incarnation.state ∧
        self4.reopen = self3.reopen ∧
        self4.incarnation.recv = self3.incarnation.recv ∧
        self4.incarnation.agreed = self3.incarnation.agreed ∧
        self4.incarnation.congestion = self3.incarnation.congestion ∧
        self4.incarnation.cc = self3.incarnation.cc ∧
        self4.incarnation.ecn = self3.incarnation.ecn ∧
        self4.incarnation.rtt = self3.incarnation.rtt ∧
        self4.incarnation.timers = self3.incarnation.timers ∧
        self4.incarnation.retrans = self3.incarnation.retrans ∧
        self4.incarnation.idle = self3.incarnation.idle ∧
        self4.incarnation.ack_owed = self3.incarnation.ack_owed ∧
        self4.incarnation.last_ack_sent = self3.incarnation.last_ack_sent ∧
        self4.incarnation.probe_answered = self3.incarnation.probe_answered ∧
        self4.incarnation.keep_alive_owed = self3.incarnation.keep_alive_owed ∧
        self4.incarnation.probes_unanswered = self3.incarnation.probes_unanswered ∧
        self4.incarnation.keep_alive_from = self3.incarnation.keep_alive_from ∧
        self4.incarnation.outstanding_since = self3.incarnation.outstanding_since ∧
        self4.incarnation.keep_alive_at = self3.incarnation.keep_alive_at ∧
        self4.incarnation.user_timeout_at = self3.incarnation.user_timeout_at ∧
        self4.incarnation.send_cold = self3.incarnation.send_cold ∧
        self4.settings = self3.settings ∧
        self4.owes = self3.owes ∧
        self4.reset = self3.reset ∧
        self4.send_buffer = self3.send_buffer ∧
        self4.recv_buffer = self3.recv_buffer := by
      cases hkarn_run with
      | karn _ hs4 =>
        rw [TcpLayerTopTimersEmitSent.sent_karn_spec] at hs4
        obtain rfl := ok_inj hs4
        split
        · exact ⟨hcms3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · split <;> exact ⟨hcms3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | skip _ =>
        exact ⟨hcms3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨hcms4, hs4_snd, hs4_st, hs4_reop, hs4_rcv, hs4_ag, hs4_cg, hs4_cc, hs4_ecn, hs4_rtt,
      hs4_tm, hs4_ret, hs4_idl, hs4_ao, hs4_las, hs4_pa, hs4_kao, hs4_pu, hs4_kaf, hs4_os,
      hs4_kaa, hs4_uta, hs4_sc, hs4_set, hs4_ow, hs4_rst, hs4_sb, hs4_rb⟩ := hs4_f
    -- Step 5: next1, max1, ACK/offered/offer_window
    let next1 : U64 := TcpEffect.sentNextSeq self4 b.plan end1
    let max1 : U64 := TcpEffect.sentMaxSeq self4 end1
    have hs5 : (if (b.plan.flags &&& arrive.ACK) != 0#u8 then do
          let (i4, tc1) ←
            if self4.incarnation.timers.ack != seq.FAR then ok (seq.FAR, true)
            else ok (self4.incarnation.timers.ack, idle)
          let c0 ←
            if (syn_fin &&& arrive.SYN) != 0#u8 then
              arrive.Conn.offered_syn bR bM eR eM
                { self4 with
                  incarnation := { self4.incarnation with
                    ack_owed := false,
                    last_ack_sent := self4.incarnation.recv.next,
                    timers := { self4.incarnation.timers with ack := i4 },
                    send := { self4.incarnation.send with next := next1, max := max1 },
                    recv := { self4.incarnation.recv with unacknowledged := 0#u8 },
                    send_cold := { self4.incarnation.send_cold with
                      first_syn_ack := conn.FirstSynAck.Gone } } } b.window
            else
              arrive.Conn.offered bR bM eR eM
                { self4 with
                  incarnation := { self4.incarnation with
                    ack_owed := false,
                    last_ack_sent := self4.incarnation.recv.next,
                    timers := { self4.incarnation.timers with ack := i4 },
                    send := { self4.incarnation.send with next := next1, max := max1 },
                    recv := { self4.incarnation.recv with unacknowledged := 0#u8 } } } b.window
          ok (c0, tc1)
        else
          ok ({ self4 with
              incarnation := { self4.incarnation with
                send := { self4.incarnation.send with next := next1, max := max1 } } }, idle)) =
        ok (self5, tc0) := by
      have hi4 : (if self4.incarnation.timers.ack != seq.FAR then ok (seq.FAR, true)
          else ok (self4.incarnation.timers.ack, idle)) =
          ok (seq.FAR, TcpEffect.sentAckTimerChanged self4 idle) := by
        unfold TcpEffect.sentAckTimerChanged
        by_cases ha : self4.incarnation.timers.ack = seq.FAR <;> simp [ha, bne_iff_ne]
      cases hack_run with
      | no_ack hno =>
        have hkb : ((b.plan.flags &&& arrive.ACK) != 0#u8) = false := by rw [hno]; decide
        simp only [hkb, Bool.false_eq_true, ↓reduceIte]
        rfl
      | ack_syn hack hsyn hoff =>
        have hkb : ((b.plan.flags &&& arrive.ACK) != 0#u8) = true := bne_iff_ne.mpr hack
        have hsb : ((syn_fin &&& arrive.SYN) != 0#u8) = true := bne_iff_ne.mpr hsyn
        simp only [hkb, ↓reduceIte, hi4, bind_ok, uncurry_apply_pair, hsb]
        rw [hoff, bind_ok]
      | ack hack hnosyn hoff =>
        have hkb : ((b.plan.flags &&& arrive.ACK) != 0#u8) = true := bne_iff_ne.mpr hack
        have hsb : ((syn_fin &&& arrive.SYN) != 0#u8) = false := by
          rw [show (syn_fin &&& arrive.SYN) = 0#u8 from hnosyn]; decide
        simp only [hkb, ↓reduceIte, hi4, bind_ok, uncurry_apply_pair, hsb, Bool.false_eq_true]
        rw [hoff, bind_ok]
    have hs5_f := sent_ack_step lwB c self4 self5 b len syn_fin next1 max1 idle tc0 ready rfl hcms4
      (hs4_rcv.trans hs3_rcv) (hs4_ag.trans hs3_ag) (hs4_ao.trans hs3_ao) (hs4_las.trans hs3_las)
      (hs4_tm.trans hs3_tm) hwf_rb hrx_sh hedge_room hedge_1g hedge_sh hnxt_le hedge_lt hs5
    obtain ⟨hcms5, hs5_st, hs5_reop, hs5_fin, hs5_iss, hs5_una, hs5_nxt, hs5_max, hs5_win,
      hs5_ag, hs5_cg, hs5_cc, hs5_ecn, hs5_rtt, hs5_tm_r, hs5_tm_p, hs5_tm_tw, hs5_tm_i, hs5_tm_w,
      hs5_ret, hs5_idl, hs5_pa, hs5_kao, hs5_pu, hs5_kaf, hs5_os, hs5_kaa, hs5_uta, hs5_sc,
      hs5_set, hs5_ow, hs5_rst, hs5_sb, hs5_rb, hs5_tc0, hs5_ack_set, hs5_ack_clr, hs5_fsa⟩ := hs5_f
    -- Steps 6-9 via SentRetransRun, SentSynFinColdRun, and SentTailRun
    obtain ⟨hcms_in, hs_in, htc_in_f, hpers_in, hret_in⟩ :=
      sentRetrans_preserves bR bM eR eM c self5 self6_in b.plan end1 now tc0 tc_in hcms5 hretrans_run
    have hrest : (do
        let self6 ←
          if syn_fin != 0#u8 then
            if b.plan.text = 0#u64 then
              if (self6_in.incarnation.cold_mask &&& conn.COLD_TX != 0#u8) = true then
                output.Conn.sent_cold bR bM eR eM self6_in b.plan c.incarnation.send.max end1 now
              else ok self6_in
            else ok self6_in
          else ok self6_in
        sentTailExec bR bM eR eM self6 tc_in now idle) = ok c1 := by
      have htail_eq := sentTailExec_of_run bR bM eR eM htail_run
      cases hsyn_fin_run with
      | cold hsf htxt0 hctx hcold =>
        have hsf' : (syn_fin != 0#u8) = true := bne_iff_ne.mpr hsf
        have hctx' : ((self6_in.incarnation.cold_mask &&& conn.COLD_TX) != 0#u8) = true := bne_iff_ne.mpr hctx
        simp only [hsf', htxt0, hctx', ↓reduceIte, hcold, bind_ok]
        exact htail_eq
      | skip hsk =>
        rcases hsk with hsf | htxt | hctx
        · have hsf' : (syn_fin != 0#u8) = false := by
            rw [show syn_fin = 0#u8 from hsf]; decide
          simp only [hsf', Bool.false_eq_true, ↓reduceIte, bind_ok]
          exact htail_eq
        · by_cases hsf' : (syn_fin != 0#u8) = true <;>
            simp only [hsf', htxt, Bool.false_eq_true, ↓reduceIte, bind_ok]
          all_goals exact htail_eq
        · have hctx' : ((self6_in.incarnation.cold_mask &&& conn.COLD_TX) != 0#u8) = false :=
            bne_eq_false_iff_eq.mpr hctx
          by_cases hsf' : (syn_fin != 0#u8) = true <;>
            by_cases ht0 : b.plan.text = 0#u64 <;>
            simp only [hsf', ht0, hctx', Bool.false_eq_true, ↓reduceIte, bind_ok]
          all_goals exact htail_eq
    have hmid_spec := sent_post_finish bR bM eR eM self5 c1 self6_in b.plan c.incarnation.send.max end1 now syn_fin tc0 idle tc_in
      hcms_in hpers_in htc_in_f hret_in hs_in hrest
    obtain ⟨self6, tc1, htail, hcms6,
      ⟨hs6_st, hs6_reop, hs6_snd, hs6_rcv, hs6_ag, hs6_cg, hs6_cc,
       hs6_rtt, hs6_ece, hs6_red, hs6_hold_le, hs6_hold_kp, hs6_tm_a, hs6_tm_tw, hs6_tm_i, hs6_tm_w, hs6_r2s,
       hs6_idl, hs6_ao, hs6_las, hs6_kao, hs6_pu, hs6_kaf, hs6_os, hs6_kaa, hs6_uta, hs6_tso, hs6_pm,
       hs6_set, hs6_ow, hs6_rst, hs6_sb, hs6_rb, hs6_us, hs6_ps, hs6_pa, hs6_handoff, hs6_cwr, hs6_ts, hs6_pr, hs6_pat⟩,
      hs6_tc1, hs6_pers, hs6_ret_emp⟩ := hmid_spec
    have hiss6 : self6.incarnation.send.iss.val ≤ self6.incarnation.send.una.val := by
      rw [hs6_snd, hs5_iss, hs5_una, hs4_snd, hs3_iss, hs3_una]
      exact ready.iss_una
    have hpers6 : self6.incarnation.timers.persist = c.incarnation.timers.persist ∧ b.plan.text = 0#u64 ∨
        self6.incarnation.timers.persist = seq.FAR := by
      rcases hs6_pers with ⟨hp, ht0⟩ | hfar
      · exact Or.inl ⟨hp.trans (hs5_tm_p.trans (by rw [hs4_tm, hs3_tm])), ht0⟩
      · exact Or.inr hfar
    have htc6 : tc1 = false → self6.incarnation.timers = c.incarnation.timers ∧ idle = false := by
      intro htc
      have ⟨ht6, htc0⟩ := hs6_tc1 htc
      have ⟨ht5, hid⟩ := hs5_tc0 htc0
      exact ⟨ht6.trans (ht5.trans (hs4_tm.trans hs3_tm)), hid⟩
    obtain ⟨hc1_outer, hc1_inc6, hc1_tr, hc1_ttw, hc1_ta, hpers_out, hioff_out, hion_out, hwake_out, howes_out⟩ :=
      sent_tail_preserves bR bM eR eM c self6 c1 b.plan now tc1 idle hiss6 hidle_iff hpers6 htc6 htail
    have hc1_st : c1.incarnation.state = self6.incarnation.state := by rw [hc1_inc6]
    have hc1_reop : c1.reopen = self6.reopen := by rw [hc1_outer]
    have hc1_snd : c1.incarnation.send = self6.incarnation.send := by rw [hc1_inc6]
    have hc1_rcv : c1.incarnation.recv = self6.incarnation.recv := by rw [hc1_inc6]
    have hc1_cg : c1.incarnation.congestion = self6.incarnation.congestion := by rw [hc1_inc6]
    have hc1_cc : c1.incarnation.cc = self6.incarnation.cc := by rw [hc1_inc6]
    have hc1_ecn : c1.incarnation.ecn = self6.incarnation.ecn := by rw [hc1_inc6]
    have hc1_ret : c1.incarnation.retrans = self6.incarnation.retrans := by rw [hc1_inc6]
    have hc1_ao : c1.incarnation.ack_owed = self6.incarnation.ack_owed := by rw [hc1_inc6]
    have hc1_las : c1.incarnation.last_ack_sent = self6.incarnation.last_ack_sent := by rw [hc1_inc6]
    have hc1_kao : c1.incarnation.keep_alive_owed = self6.incarnation.keep_alive_owed := by rw [hc1_inc6]
    have hc1_pu : c1.incarnation.probes_unanswered = self6.incarnation.probes_unanswered := by rw [hc1_inc6]
    have hc1_kaf : c1.incarnation.keep_alive_from = self6.incarnation.keep_alive_from := by rw [hc1_inc6]
    have hc1_os : c1.incarnation.outstanding_since = self6.incarnation.outstanding_since := by rw [hc1_inc6]
    have hc1_pa : c1.incarnation.probe_answered = self6.incarnation.probe_answered := by rw [hc1_inc6]
    have hc1_sc : c1.incarnation.send_cold = self6.incarnation.send_cold := by rw [hc1_inc6]
    refine {
      cold_mask_sound := by
          have hcm : c1.cold_mask = self6.cold_mask := by unfold conn.Conn.cold_mask; rw [hc1_inc6]
          constructor
          · intro hct; rw [hcm]; apply hcms6.1; unfold coldTx conn.Conn.state at hct ⊢
            rw [hc1_outer, hc1_inc6] at hct; exact hct
          · intro hcr; rw [hcm]; apply hcms6.2
            unfold coldRx at hcr ⊢
            dsimp only [conn.Conn.send_cold, conn.Conn.congestion, conn.Conn.retrans,
              conn.Conn.ecn, conn.Conn.agreed, conn.Conn.recv_cold] at hcr ⊢
            rw [hc1_outer, hc1_inc6] at hcr; exact hcr
      congestion_eq := hc1_cg.trans (hs6_cg.trans (hs5_cg.trans (hs4_cg.trans hs3_cg)))
      cc_eq := hc1_cc.trans (hs6_cc.trans (hs5_cc.trans (hs4_cc.trans hs3_cc)))
      ts_offset_eq := (congrArg conn.SendCold.ts_offset hc1_sc).trans (hs6_tso.trans ((congrArg conn.SendCold.ts_offset hs5_sc).trans ((congrArg conn.SendCold.ts_offset hs4_sc).trans (congrArg Prod.fst hs3_tso))))
      ts_sent := tsSent_congr hs6_ts
        (by rw [hs5_ag, hs4_ag, hs3_ag])
        ((congrArg conn.SendCold.ts_bytes hs5_sc).trans ((congrArg conn.SendCold.ts_bytes hs4_sc).trans
          (congrArg (fun q => q.2.1) hs3_tso))).symm
        ((congrArg conn.SendCold.ts_bytes_at hs5_sc).trans ((congrArg conn.SendCold.ts_bytes_at hs4_sc).trans
          (congrArg (fun q => q.2.2) hs3_tso))).symm
        (congrArg conn.SendCold.ts_bytes hc1_sc) (congrArg conn.SendCold.ts_bytes_at hc1_sc)
      probe_sent := probeSent_congr hs6_pr
        (hs5_win.trans ((congrArg conn.Sending.window hs4_snd).trans hs3_win)).symm
        (by
          rw [hs5_st.trans (hs4_st.trans hs3_st)]
          by_cases hF : (syn_fin &&& arrive.FIN != 0#u8) = true
          · simp only [hF, ↓reduceIte]; cases c.incarnation.state <;> rfl
          · simp only [hF, ↓reduceIte, Bool.false_eq_true])
        (hs5_pa.trans (hs4_pa.trans hs3_pa)).symm hc1_pa
      path_mss_eq := (congrArg conn.SendCold.path_mss hc1_sc).trans ((congrArg Prod.fst hs6_pm).trans
        ((congrArg conn.SendCold.path_mss hs5_sc).trans ((congrArg conn.SendCold.path_mss hs4_sc).trans
          (congrArg Prod.fst hs3_pm))))
      first_syn_ack_eq := by
        have h6 : self6.incarnation.send_cold.first_syn_ack =
            self5.incarnation.send_cold.first_syn_ack := congrArg Prod.snd hs6_pm
        have h3 : self3.incarnation.send_cold.first_syn_ack =
            c.incarnation.send_cold.first_syn_ack := congrArg Prod.snd hs3_pm
        rw [hc1_sc, h6, hs5_fsa, hs4_sc, h3]
      probe_at_sent := probeAtSent_right
        (probeAtSent_left hs6_pat
          (hs5_win.trans ((congrArg conn.Sending.window hs4_snd).trans hs3_win)).symm
          (hs5_una.trans ((congrArg conn.Sending.una hs4_snd).trans hs3_una)).symm
          (congrArg conn.RetransLimits.probe_at (hs5_ret.trans (hs4_ret.trans hs3_ret))).symm)
        (congrArg conn.RetransLimits.probe_at hc1_ret)
      r2_syn_ms_eq := (congrArg conn.RetransLimits.r2_syn_ms hc1_ret).trans (hs6_r2s.trans (congrArg conn.RetransLimits.r2_syn_ms (hs5_ret.trans (hs4_ret.trans hs3_ret))))
      next_rtt_config_eq := sent_next_rtt_config bR bM eR eM c c1 b now hrun
      ecn_cwr_eq := by
        rw [hc1_ecn, hs6_cwr]
        unfold sentCwrAfter
        rw [hs5_ecn, hs4_ecn, hs3_ecn, hs5_ag, hs4_ag, hs3_ag, hs5_win, hs4_snd, hs3_win]
      ecn_ece_eq := (congrArg conn.EcnState.ece_owed hc1_ecn).trans (hs6_ece.trans (congrArg conn.EcnState.ece_owed (hs5_ecn.trans (hs4_ecn.trans hs3_ecn))))
      ecn_reduced_eq := (congrArg conn.EcnState.reduced_until hc1_ecn).trans (hs6_red.trans (congrArg conn.EcnState.reduced_until (hs5_ecn.trans (hs4_ecn.trans hs3_ecn))))
      ecn_hold_le := fun ht => by
        have h1 := hs6_hold_le (by rw [← hc1_ecn]; exact ht)
        rwa [hs5_ecn, hs4_ecn, hs3_ecn] at h1
      ecn_hold_kept := (congrArg conn.EcnState.timer_hold hc1_ecn).trans
        (hs6_hold_kp.trans (congrArg conn.EcnState.timer_hold (hs5_ecn.trans (hs4_ecn.trans hs3_ecn))))
      fin_eq := (congrArg conn.Sending.fin hc1_snd).trans ((congrArg conn.Sending.fin hs6_snd).trans (hs5_fin.trans ((congrArg conn.Sending.fin hs4_snd).trans hs3_fin)))
      state_eq := hc1_st.trans (hs6_st.trans (hs5_st.trans (hs4_st.trans hs3_st)))
      reopen_eq := hc1_reop.trans (hs6_reop.trans (hs5_reop.trans (hs4_reop.trans hs3_reop)))
      ack_set := fun ha => by
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hs5_ack_set ha
        refine ⟨hc1_ao.trans (hs6_ao.trans a1), hc1_las.trans (hs6_las.trans a2),
          hc1_ta.trans (hs6_tm_a.trans a3), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hc1_rcv, hs6_rcv]; exact a4
        · rw [hc1_rcv, hs6_rcv]; exact a5
        · rw [hc1_rcv, hs6_rcv]; exact a6
        · rw [hc1_rcv, hs6_rcv]; exact a7
        · rw [hc1_rcv, hs6_rcv]; exact a8
        · rw [hc1_rcv, hs6_rcv]; exact a9
        · intro hs; rw [hc1_rcv, hs6_rcv]; exact a10 hs
        · intro hs; rw [hc1_rcv, hs6_rcv]; exact a11 hs
      ack_clear := fun ha => by
        obtain ⟨a1, a2, a3, a4, a5⟩ := hs5_ack_clr ha
        exact ⟨hc1_ao.trans (hs6_ao.trans a1), hc1_las.trans (hs6_las.trans a2),
          hc1_ta.trans (hs6_tm_a.trans a3), by rw [hc1_rcv, hs6_rcv]; exact a4,
          by rw [hc1_rcv, hs6_rcv]; exact a5⟩
      persist_eq := hpers_out
      idle_off := fun hoff => by
        obtain ⟨o1, o2, o3⟩ := hioff_out hoff
        obtain ⟨i1, i3, i4⟩ := hs2_ioff hoff
        exact ⟨o1.trans (hs6_kaa.trans (hs5_kaa.trans (hs4_kaa.trans hs3_kaa))),
          o2.trans (hs6_uta.trans (hs5_uta.trans (hs4_uta.trans hs3_uta))),
          o3.trans (hs6_tm_i.trans (hs5_tm_i.trans (by rw [hs4_tm, hs3_tm]))),
          hc1_kao.trans (hs6_kao.trans (hs5_kao.trans (hs4_kao.trans (hs3_kao.trans i1)))),
          by
            rw [hc1_pu, hs6_pu, hs5_pu, hs4_pu, hs3_pu, hs2_pu, hoff],
          hc1_kaf.trans (hs6_kaf.trans (hs5_kaf.trans (hs4_kaf.trans (hs3_kaf.trans i3)))),
          hc1_os.trans (hs6_os.trans (hs5_os.trans (hs4_os.trans (hs3_os.trans i4))))⟩
      idle_on := fun hon => by
        obtain ⟨n1, n2, n3⟩ := hion_out hon
        exact ⟨n1, n2, n3,
          by rw [hc1_kaf, hs6_kaf, hs5_kaf, hs4_kaf, hs3_kaf]; exact hs2_kaf,
          by rw [hc1_os, hs6_os, hs5_os, hs4_os, hs3_os]; exact hs2_os,
          fun hfar => by rw [hc1_kao, hs6_kao, hs5_kao, hs4_kao, hs3_kao]; exact hs2_ka_far hfar⟩
      probes_unanswered_eq := by rw [hc1_pu, hs6_pu, hs5_pu, hs4_pu, hs3_pu, hs2_pu]
      keep_alive_from_eq := by rw [hc1_kaf, hs6_kaf, hs5_kaf, hs4_kaf, hs3_kaf]; exact hs2_kafe
      first_handoff_cleared_or_kept := by
        rw [hc1_ret]
        rcases hs6_handoff with cleared | kept
        · exact Or.inl cleared
        · exact Or.inr (kept.trans (congrArg conn.RetransLimits.first_handoff (hs5_ret.trans (hs4_ret.trans hs3_ret))))
      una_since_le := fun hle => by
        rw [hc1_ret]; exact hs6_us (by rw [hs5_ret, hs4_ret, hs3_ret]; exact hle)
      probe_since_ok := fun hp => by
        rw [hc1_ret]; exact hs6_ps (by rw [hs5_ret, hs4_ret, hs3_ret]; exact hp)
      probe_answered_le := fun hp => by
        rw [hc1_pa] at hp
        have := hs6_pa hp
        rw [hs5_pa, hs4_pa, hs3_pa] at this; exact this
      keep_alive_owed_no := fun hno => by
        rw [hc1_kao, hs6_kao, hs5_kao, hs4_kao, hs3_kao]; exact hs2_ka_no hno
      wake_eq := hwake_out
      owes_kept := fun hcond =>
        (howes_out hcond).trans (hs6_ow.trans (hs5_ow.trans (hs4_ow.trans hs3_ow)))
      retransmit_kept_empty := fun he =>
        hc1_tr.trans ((hs6_ret_emp (hend1_eq.trans he)).trans (hs5_tm_r.trans (by rw [hs4_tm, hs3_tm]))) }

end SentPostSpec

#print axioms sent_post_spec

end TcpLayerTopTimersRowEmitResidual
