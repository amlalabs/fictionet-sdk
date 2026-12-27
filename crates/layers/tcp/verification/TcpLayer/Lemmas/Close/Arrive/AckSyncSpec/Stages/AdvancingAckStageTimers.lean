import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Lemmas.Row.Edge.Taken
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Duplicate.DuplicateTotalCapSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaInnerTimerFrame
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Arrive.EceHoldStart

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveCcSpec TcpLayerTopCloseArriveUnaSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveAckSyncSpec

/-- What the ACK stage writes to the flight store and to output debt. -/
structure AckStageFlightPost {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (law : PoolProofs.Lawful eR eM) (before after : conn.Conn B E) (ack : U64) : Prop where
  wf : PlanningFlightWf law after
  changes :
    if before.send.una.val < ack.val then
      ∃ pending : Bool, flight.Flight.acknowledge eR eM before.flight ack = ok (pending, after.flight) ∧
        after.owes = (if pending then true else before.owes)
    else after.flight = before.flight ∧ after.owes = before.owes

section SyncAck
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The advancing, duplicate or no-op ACK stage of `arrive_ack_with` (after the SACK and
ECE steps, on the row `self2` they leave; an advance on an ECN-Echo starts its hold,
`TcpEffect.startEceHold`): the row it returns, its kept invariants and fields,
and its timers: the delayed-ACK, persist and TIME-WAIT timers and the TIME-WAIT far flag kept,
and the wake time exact or the timers as they were. -/
theorem ack_stage_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (ack mw' : U64) (ece_on newSack tells : Bool)
    (plain : seg.text = 0#usize → seg.flags &&& arrive.FIN = 0#u8 → tells = true)
    (sk1 : assemble.Runs E) (segments : U64) (cm1 cm2 : U8)
    (tm2 : conn.Timers) (cg2 : congestion.Congestion)
    (ecn2 : conn.EcnState) (cb2 : congestion.Cubic)
    (hack_le : ack.val ≤ c.send.max.val)
    (hcms2 : ColdMaskSound ({ c with
      sacked := sk1, incarnation.send.max_window := mw', incarnation.send_cold.ep_seg_sent := segments,
      incarnation.cold_mask := cm2, incarnation.timers := tm2,
      incarnation.congestion := cg2, incarnation.ecn := ecn2,
      incarnation.cc.cubic := cb2 } : conn.Conn B E))
    (hsend_buf : RingWf lwB c.send_buffer)
    (flightWf : PlanningFlightWf lwE c)
    (hsk1_inv : TcpLayerSackInv.RunsInv lwE sk1 (c.send.una.val + 1) c.send.max.val)
    (hsk1_cap : (lwE.view sk1.rows).length = (lwE.view c.sacked.rows).length)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    (hwf2 : CongestionWf cg2 cb2)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hdef2 : (cm2.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (he2_1 : ecn2.enabled = c.ecn.enabled) (he2_2 : ecn2.ece_owed = c.ecn.ece_owed)
    (h2_persist : tm2.persist = c.timers.persist) (h2_ack : tm2.ack = c.timers.ack)
    (h2_tw : tm2.time_wait = c.timers.time_wait)
    (h2_wake : tm2.wake.val = min tm2.retransmit.val
        (min tm2.ack.val (min tm2.time_wait.val (min tm2.persist.val tm2.idle.val))) ∨
      tm2 = c.timers) :
    let c0 : conn.Conn B E := { c with incarnation.send := { c.send with max_window := mw' }, recovery_exit := none }
    let self1 : conn.Conn B E := { c0 with
      sacked := sk1, incarnation.send_cold.ep_seg_sent := segments, incarnation.cold_mask := cm1 }
    let self2 : conn.Conn B E := { self1 with
      incarnation.cold_mask := cm2, incarnation.timers := tm2, incarnation.congestion := cg2,
      incarnation.ecn := ecn2, incarnation.cc := { self1.cc with cubic := cb2 } }
    ∃ self3 : conn.Conn B E,
    (if (self2.send.una < ack) && (ack <= self2.send.max) then do
      let advanced ← arrive.Conn.advance_una_inner iR iM eR eM self2 ack seg.stamps ece_on
      ok (TcpEffect.startEceHold c.ecn ece_on advanced)
     else if (((ack = self2.send.una) && tells) && (self2.send.max > self2.send.una)) &&
         (self2.send.una > self2.send.iss) then
       arrive.Conn.duplicate iR iM eR eM self2 seg ece_on newSack
     else ok self2) = ok self3 ∧
    ColdMaskSound self3 ∧
    (self3.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    CongestionWf self3.congestion self3.cc.cubic ∧
    (RttProofs.tcp self3.rtt).Bounded ∧ (self3.rtt_config = c.rtt_config ∧ self3.next_rtt_config = c.next_rtt_config) ∧
    RingWf lwB self3.send_buffer ∧
    (lwB.view self3.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
    TcpLayerSackInv.RunsInv lwE self3.sacked (self3.send.una.val + 1) self3.send.max.val ∧
    (lwE.view self3.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
    self3.state = c.state ∧ AckStageFlightPost lwE c self3 ack ∧ self3.ack_owed = c.ack_owed ∧
    self3.nagle = c.nagle ∧ self3.idle = c.idle ∧ self3.keep_alive_owed = c.keep_alive_owed ∧
    self3.ts_recent = c.ts_recent ∧ self3.now = c.now ∧ self3.last_ack_sent = c.last_ack_sent ∧
    self3.last_send = c.last_send ∧ self3.ack_delay_ms = c.ack_delay_ms ∧ self3.ends = c.ends ∧
    self3.tx_base_sum = c.tx_base_sum ∧ self3.tx_max_len = c.tx_max_len ∧ self3.agreed = c.agreed ∧
    self3.send.iss = c.send.iss ∧
    self3.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
    self3.send.next = (if c.send.una.val < ack.val then
      (if c.send.next < ack then ack else c.send.next) else c.send.next) ∧
    self3.send.max = c.send.max ∧ self3.send.max_window = mw' ∧ self3.send.fin = c.send.fin ∧
    self3.recv = c.recv ∧ self3.opened = c.opened ∧ self3.isn = c.isn ∧
    self3.probes_unanswered = c.probes_unanswered ∧ self3.bound = c.bound ∧ self3.reset = c.reset ∧
    self3.keep_alive_ms = c.keep_alive_ms ∧ self3.user_timeout_ms = c.user_timeout_ms ∧
    self3.last_heard = c.last_heard ∧ self3.keep_alive_from = c.keep_alive_from ∧
    self3.soft_error = c.soft_error ∧ self3.generation = c.generation ∧
    self3.tos = c.tos ∧ self3.hop_limit = c.hop_limit ∧ self3.reports = c.reports ∧
    self3.challenge = c.challenge ∧ self3.recv_cold = c.recv_cold ∧
    self3.settings.algorithm = c.settings.algorithm ∧ self3.offer_timestamps = c.offer_timestamps ∧
    self3.settings = c.settings ∧ self3.settings.r2_ms = c.settings.r2_ms ∧
    self3.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧
    self3.retrans.probe_seen = c.retrans.probe_seen ∧
    self3.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
    self3.send_cold.urgent = c.send_cold.urgent ∧ self3.send_cold.path_mss = c.send_cold.path_mss ∧
    self3.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at ∧
    self3.send_cold.ts_bytes = c.send_cold.ts_bytes ∧
    self3.send_cold.ts_offset = c.send_cold.ts_offset ∧
    self3.ecn.enabled = c.ecn.enabled ∧ self3.ecn.ece_owed = c.ecn.ece_owed ∧
    self3.timers.persist = c.timers.persist ∧ self3.timers.ack = c.timers.ack ∧
    self3.timers.time_wait = c.timers.time_wait ∧ self3.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
    (self3.timers.wake.val = min self3.timers.retransmit.val
      (min self3.timers.ack.val (min self3.timers.time_wait.val
        (min self3.timers.persist.val self3.timers.idle.val))) ∨
     self3.timers = c.timers) ∧
    self3.send.window = c.send.window ∧ self3.send.wl1 = c.send.wl1 ∧
    (self3.send.wl2 = c.send.wl2 ∧ TcpLayerEdge.Same c.send self3.send) ∧
    (c.send.una.val < ack.val →
      self3.send_buffer.len.val = c.send_buffer.len.val -
        (min ack.val (match c.send.fin with
          | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
          max c.send.una.val (c.send.iss.val + 1)) ∧
      ∀ k, k < self3.send_buffer.len.val →
        ringByteAt lwB self3.send_buffer k = ringByteAt lwB c.send_buffer
          ((min ack.val (match c.send.fin with
            | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
            max c.send.una.val (c.send.iss.val + 1)) + k)) ∧
    (¬ c.send.una.val < ack.val → self3.send_buffer = c.send_buffer) ∧
    (¬ c.send.una.val < ack.val →
      self3.timers = tm2 ∧ self3.rtt = c.rtt ∧ self3.reopen = c.reopen ∧
      self3.retrans = c.retrans ∧ self3.retrans.retry_since = c.retrans.retry_since ∧
      self3.keep_alive_at = c.keep_alive_at ∧ self3.user_timeout_at = c.user_timeout_at ∧
      self3.send_cold.urgent_active = c.send_cold.urgent_active ∧
      self3.ecn.timer_hold = ecn2.timer_hold) ∧
    (¬ c.send.una.val < ack.val →
      AckDuplicateOutcome self2 self3 seg ack ece_on ∧
      (¬ DuplicateAckEntry self2 seg ack →
        self3.congestion.recover = self2.congestion.recover ∧
        self3.congestion.recovery = self2.congestion.recovery)) ∧
    (c.send.una.val < ack.val → ack = c.send.max →
      (self2.ecn.timer_hold = true ∨ self3.ecn.timer_hold = true) →
      ((ece_on = true → ecn2.reduced_until = c.ecn.reduced_until) ∧
        self3.timers.retransmit = ecn2.hold_end) ∨
      (core.num.U64.saturating_add self3.now (TcpEffect.rtoMs self3)).val ≤ self3.timers.retransmit.val) ∧
    self3.probe_answered = c.probe_answered ∧ self3.congestion.repair = cg2.repair ∧
    self3.congestion.mss = cg2.mss ∧
    self3.ecn.timer_hold = ecn2.timer_hold ∧
    (c.send.una.val < ack.val → ack = c.send.max → ecn2.timer_hold = false →
      self3.timers.retransmit = seq.FAR) ∧
    (c.send.una.val < ack.val →
      assemble.Runs.prune_below eR eM sk1 ack = ok self3.sacked ∨
        (self3.sacked = sk1 ∧ sk1.len.val = 0)) ∧
    (¬ c.send.una.val < ack.val → self3.sacked = sk1) ∧
    (c.send.una.val < ack.val →
      ∃ advanced, self3 = TcpEffect.startEceHold c.ecn ece_on advanced ∧ advanced.ecn = ecn2) ∧
    (¬ c.send.una.val < ack.val →
      TcpEffect.DuplicateStage iR iM eR eM self2 self2 self3 seg ack ece_on newSack) ∧ self3.orphaned = c.orphaned := by
  intro c0 self1 self2
  have flightBefore : PlanningFlightWf lwE self2 := ⟨flightWf.bounds, flightWf.beforeSyn⟩
  by_cases hadv : c.send.una.val < ack.val
  · have hcond : ((self2.send.una < ack) && (ack <= self2.send.max)) = true := by
      simp only [self2, self1, c0, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hadv, hack_le⟩
    have hacked_u : min ack.val (match self2.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max self2.send.una.val (self2.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits := by
      change min ack.val _ - max c.send.una.val (c.send.iss.val + 1) < _
      have : min ack.val (match c.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) ≤ ack.val := Nat.min_le_left _ _
      have : c.send.una.val ≤ max c.send.una.val (c.send.iss.val + 1) := Nat.le_max_left _ _
      omega
    obtain ⟨s3, hs3_run, h_st, flightPost, h_ao, _, h_na, h_id, h_kao, h_tsr, h_def3, h_cms3,
      _, _, h_now, h_las, h_ls, h_ad, h_en, h_tbs, h_tml, h_ag,
      h_ack3, h_tw3, h_persist, _, h_wake3, h_iss, h_una, h_nxt, h_max, h_win, h_wl1, h_wl2, h_mw, h_fin,
      h_bwf, h_bcap, h_blen, h_bbytes, h_rcv, h_wf3, h_bd3, h_rcfg, h_op, h_isn, h_pu, h_pa,
      h_bnd, h_rst, h_kam, h_utm, h_lh, h_kaf, _, _, h_se, h_gen,
      h_r1m, h_r2m, h_r2sm, h_ps, h_nao, h_tos, h_hl, h_rep, h_ch, h_ecn3, h_rcold,
      h_alg, h_ots, _, h_twf3, _, h_sk3, h_skcap3, h_scu, _, h_scpm, h_sctba, h_sctb, h_scto, repair⟩ :=
      advance_una_inner_total_spec iR iM eR eM lwB lwE self2 ack seg.stamps ece_on
        hcms2 hsend_buf flightBefore.bounds hsk1_inv hiss_lo hiss_hi huna_ge hadv hack_le hmax_lim
        hwf2 hvalid hbound hacked_u
    obtain ⟨seen, seenRun, -, -, mssAdv, stopped, pruned⟩ :=
      advance_una_inner_keeps_recovery_point iR iM eR eM lwB lwE self2 ack seg.stamps ece_on
        hcms2 hsend_buf flightBefore.bounds hsk1_inv hiss_lo hiss_hi huna_ge hadv hack_le hmax_lim
        hwf2 hvalid hbound hacked_u
    have hseen : seen = s3 := TcpLayerArrive.ok_inj (seenRun.symm.trans hs3_run)
    rw [hseen] at mssAdv stopped pruned
    obtain ⟨nrRow, nrRun, h_nrtt, h_owner⟩ :=
      advance_una_inner_host_frame iR iM eR eM lwB lwE self2 ack seg.stamps ece_on
        hcms2 hsend_buf flightBefore.bounds hsk1_inv hiss_lo hiss_hi huna_ge hadv hack_le hmax_lim
        hwf2 hvalid hbound hacked_u
    rw [TcpLayerArrive.ok_inj (nrRun.symm.trans hs3_run)] at h_nrtt h_owner
    have stageFlight : AckStageFlightPost lwE c s3 ack := by
      refine ⟨TcpLayerArrive.advance_una_inner_preserves_planning_flight iR iM eR eM
        flightBefore huna_ge hadv hack_le hmax_lim hs3_run, ?_⟩
      obtain ⟨_, pending, _, _, flightAck, owed⟩ := flightPost.updates
      simp only [hadv, ↓reduceIte]
      exact ⟨pending, flightAck, owed⟩
    have others := TcpEffect.eceHoldTimers_others c.ecn ece_on s3
    have holds : s3.ecn.timer_hold = ecn2.timer_hold := congrArg conn.EcnState.timer_hold h_ecn3
    refine ⟨TcpEffect.startEceHold c.ecn ece_on s3,
      by simp only [hcond, ↓reduceIte, hs3_run, bind_ok], h_cms3, h_def3.trans hdef2,
      h_wf3, h_bd3, ⟨h_rcfg, h_nrtt⟩, h_bwf, h_bcap,
      (by
        change TcpLayerSackInv.RunsInv lwE s3.sacked (s3.incarnation.send.una.val + 1) s3.incarnation.send.max.val
        rw [h_una, h_max]; exact h_sk3), h_skcap3.trans hsk1_cap,
      h_st, ⟨⟨stageFlight.wf.bounds, stageFlight.wf.beforeSyn⟩, stageFlight.changes⟩, h_ao, h_na, h_id, h_kao, h_tsr, h_now, h_las, h_ls, h_ad, h_en,
      h_tbs, h_tml, h_ag, h_iss,
      h_una.trans (by simp only [hadv, ↓reduceIte]), h_nxt.trans (by simp only [hadv, ↓reduceIte]; rfl), h_max, h_mw, h_fin,
      h_rcv, h_op, h_isn, h_pu, h_bnd, h_rst, h_kam, h_utm, h_lh, h_kaf, h_se, h_gen,
      h_tos, h_hl, h_rep, h_ch, h_rcold, h_alg, h_ots, h_r1m, h_r2m, h_r2sm, h_ps, h_nao,
      h_scu, h_scpm, h_sctba, h_sctb, h_scto,
      (congrArg conn.EcnState.enabled h_ecn3).trans he2_1,
      (congrArg conn.EcnState.ece_owed h_ecn3).trans he2_2,
      others.1.trans (h_persist.trans h2_persist), others.2.1.trans (h_ack3.trans h2_ack),
      others.2.2.1.trans (h_tw3.trans h2_tw), h_twf3, ?_, h_win, h_wl1, h_wl2,
      fun _ => ⟨h_blen, h_bbytes⟩, fun h => absurd hadv h, fun h => absurd hadv h, fun h => absurd hadv h, ?_,
      h_pa, repair, mssAdv, holds, ?_,
      fun _ => pruned, fun h => absurd hadv h, fun _ => ⟨s3, rfl, h_ecn3⟩, fun h => absurd hadv h, h_owner⟩
    · rcases TcpEffect.eceHoldTimers_wake c.ecn ece_on s3 with set | same
      · exact Or.inl ((congrArg UScalar.val set).trans (TcpEffect.wakeOf_val _))
      · simp only [TcpEffect.startEceHold, conn.Conn.timers, same]
        rcases h_wake3 with h | h
        · exact Or.inl h
        · rw [h]; exact h2_wake
    rotate_left
    · intro _ full off
      rw [TcpEffect.startEceHold_of_free (holds.trans off)]
      exact stopped full off
    intro _ full hold
    obtain ⟨actual, actualRun, timer⟩ := advance_una_inner_full_ack_timer iR iM eR eM lwB lwE
      self2 ack seg.stamps ece_on hcms2 hsend_buf flightBefore.bounds hsk1_inv hiss_lo hiss_hi huna_ge hadv hack_le hmax_lim
      hwf2 hvalid hbound hacked_u
    obtain rfl := TcpLayerArrive.ok_inj (actualRun.symm.trans hs3_run)
    have held : self2.ecn.timer_hold = true :=
      hold.elim id holds.symm.trans
    have kept : actual.timers.retransmit = ecn2.hold_end := timer full held
    have sameEcn : actual.incarnation.ecn = ecn2 := h_ecn3
    rcases TcpEffect.startEceHold_cases c.ecn ece_on actual with ⟨set, -⟩ | same
    · exact Or.inr ((TcpEffect.le_holdEndFrom _ _).trans (congrArg UScalar.val set).ge)
    · by_cases reacted : ece_on = true ∧ ecn2.reduced_until ≠ c.ecn.reduced_until
      · obtain ⟨rfl, moved⟩ := reacted
        have late := TcpEffect.startEceHold_reacted (before := c.ecn) (row := actual)
          (by rw [sameEcn]; exact moved) (by rw [sameEcn]; exact held)
        exact Or.inr ((TcpEffect.le_holdEndFrom _ _).trans (congrArg UScalar.val late.1).ge)
      · exact Or.inl ⟨fun echo => not_not.mp fun moved => reacted ⟨echo, moved⟩,
          (congrArg (fun row => row.incarnation.timers.retransmit) same).trans kept⟩
  · have hcond : ((self2.send.una < ack) && (ack <= self2.send.max)) = false := by
      simp only [self2, self1, c0, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact Or.inl hadv
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have flightUnchanged {after : conn.Conn B E} (keeps : PlanningFlightWf lwE after)
        (tracked : after.flight = c.flight) (owed : after.owes = c.owes) :
        AckStageFlightPost lwE c after ack :=
      ⟨keeps, by simp only [hadv, ↓reduceIte]; exact ⟨tracked, owed⟩⟩
    by_cases hdup : (((ack = self2.send.una) && tells) && (self2.send.max > self2.send.una)) &&
        (self2.send.una > self2.send.iss)
    · have atUna : TcpEffect.AckOfFlight self2 ack := by
        have guard := hdup
        simp only [Bool.and_eq_true, decide_eq_true_eq] at guard
        exact ⟨guard.1.1.1, guard.1.2, guard.2⟩
      have hlt_m := atUna.2.1
      obtain ⟨cm3, rs3, cg3, ka3, ecn3, sc3, cb3, hdup_run, hwf3, hdef3, hcms3,
        he3_1, he3_2, he3_hold, hu3, hua3, hpm3, htba3, htb3, hto3, fresh, notFresh, cap, repair, recovery, mssDup, -⟩ :=
        duplicate_total_cap_spec iR iM eR eM lwE self2 seg ece_on newSack hcms2 hsk1_inv
          (by change seq.CYCLE.val ≤ c.send.una.val; omega) hlt_m hmax_lim hwf2
      refine ⟨{ self2 with
          incarnation.cold_mask := cm3, incarnation.resend := rs3, incarnation.congestion := cg3,
          incarnation.karn := { self2.karn with active := ka3 },
          incarnation.ecn := ecn3, incarnation.send_cold := sc3,
          incarnation.cc := { self2.cc with cubic := cb3 } },
        by simp only [hdup, ↓reduceIte, hdup_run], hcms3, hdef3.trans hdef2,
        hwf3, hbound, ⟨rfl, rfl⟩, hsend_buf, rfl, hsk1_inv, hsk1_cap,
        rfl, flightUnchanged ⟨flightWf.bounds, flightWf.beforeSyn⟩ rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, by simp only [hadv, ↓reduceIte]; rfl, by simp only [hadv, ↓reduceIte]; rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        hu3, hpm3, htba3, htb3, hto3, he3_1.trans he2_1, he3_2.trans he2_2, h2_persist, h2_ack, h2_tw, rfl, h2_wake,
        rfl, rfl, ⟨rfl, rfl, rfl⟩, fun h => absurd h hadv, fun _ => rfl,
        fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hua3, he3_hold⟩, ?_, fun advancing => (hadv advancing).elim,
        rfl, repair, mssDup, he3_hold, fun h => absurd h hadv, fun h => absurd h hadv, fun _ => rfl,
        fun h => absurd h hadv, fun _ => .ran atUna hdup_run, rfl⟩
      have again (test : duplicateAckTest self2 seg ack = true)
          (guard : DuplicateFirstGuard self2 seg.window) : DuplicateRetransmits self2 seg :=
        (duplicateAckEntry_iff.mp ⟨test, guard⟩).2
      intro _
      refine ⟨⟨rfl, rfl, fun quiet => notFresh fun first => ?_, fun test guard => fresh (again test guard),
        fun test guard capped => cap (again test guard) capped⟩,
        fun noEntry => recovery fun first => noEntry (duplicateAckEntry_iff.mpr ⟨atUna, first⟩)⟩
      have entry := duplicateAckEntry_iff.mpr ⟨atUna, first⟩
      exact quiet.elim (· entry.1) (· entry.2)
    · have carries (atUna : TcpEffect.AckOfFlight self2 ack) :
          ¬ (seg.text = 0#usize ∧ seg.flags &&& arrive.FIN = 0#u8) := fun bare => hdup (by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨atUna.1, plain bare.1 bare.2⟩, atUna.2.1⟩, atUna.2.2⟩)
      refine ⟨self2, by simp only [hdup, Bool.false_eq_true, ↓reduceIte], hcms2, hdef2, hwf2, hbound, ⟨rfl, rfl⟩, hsend_buf, rfl,
        hsk1_inv, hsk1_cap,
        rfl, flightUnchanged flightBefore rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, by simp only [hadv, ↓reduceIte]; rfl, by simp only [hadv, ↓reduceIte]; rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, he2_1, he2_2, h2_persist, h2_ack, h2_tw, rfl, h2_wake,
        rfl, rfl, ⟨rfl, rfl, rfl⟩, fun h => absurd h hadv, fun _ => rfl,
        fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, fun advancing => (hadv advancing).elim,
        rfl, rfl, rfl, rfl, fun h => absurd h hadv, fun h => absurd h hadv, fun _ => rfl,
        fun h => absurd h hadv, fun _ => .kept rfl carries, rfl⟩
      have noSource : duplicateAckTest self2 seg ack ≠ true :=
        fun test => have ⟨atUna, bare⟩ := duplicateAckTest_iff.mp test
          carries atUna bare
      intro _
      exact ⟨⟨rfl, rfl, fun _ => rfl, fun impossible _ => (noSource impossible).elim,
        fun impossible _ _ => (noSource impossible).elim⟩, fun _ => ⟨rfl, rfl⟩⟩

/-- One RTO after now is the largest time only when the sum is past it. -/
private theorem far_of_rtoFromNow {row : conn.Conn B E} (far : TcpEffect.rtoFromNow row = seq.FAR) :
    seq.FAR.val ≤ row.now.val + max 1000 row.rtt.rto.val := by
  have sat := congrArg UScalar.val far
  unfold TcpEffect.rtoFromNow at sat
  rw [core.num.U64.saturating_add_val_eq, TcpEffect.rtoMs_val] at sat
  have bound := Nat.min_le_right (UScalar.max .U64)
    (row.now.val + min row.rtt.rto.val seq.FAR.val)
  rw [sat] at bound
  omega

theorem advancing_ack_stage_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (row next : conn.Conn B E) (ack : U64) (seg : arrive.Seg) (ece : Bool) (before : conn.EcnState)
    (fallback : Result (conn.Conn B E))
    (run : (if (row.send.una < ack) && (ack <= row.send.max) then do
      let advanced ← arrive.Conn.advance_una_inner iR iM eR eM row ack seg.stamps ece
      ok (TcpEffect.startEceHold before ece advanced)
      else fallback) = ok next)
    (mask : ColdMaskSound row) (ring : RingWf lwB row.send_buffer)
    (flightWf : RowFlightWf lwE row)
    (sack : TcpLayerSackInv.RunsInv lwE row.sacked (row.send.una.val + 1) row.send.max.val)
    (issLo : seq.CYCLE.val ≤ row.send.iss.val) (issHi : row.send.iss.val < seq.LIMIT.val)
    (una : row.send.iss.val ≤ row.send.una.val) (ackMax : ack.val ≤ row.send.max.val)
    (maxLim : row.send.max.val ≤ seq.LIMIT.val)
    (congestion : CongestionWf row.congestion row.cc.cubic)
    (valid : (RttProofs.config row.rtt_config).Valid) (bounded : (RttProofs.tcp row.rtt).Bounded)
    (flight : row.send.max.val - row.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    (advancing : row.send.una.val < ack.val) :
    (ack.val < row.send.max.val → next.timers.retransmit ≠ seq.FAR ∨
      seq.FAR.val ≤ next.now.val + max 1000 next.rtt.rto.val ∨
      (next.ecn.timer_hold = true ∧
        ((row.ecn.timer_hold = true ∧ next.timers.retransmit = row.ecn.hold_end) ∨
          (before.timer_hold = true ∧ next.timers.retransmit = before.hold_end)))) ∧
    AckAdvancingKarn row next ack ∧
    (row.send.iss.val < row.send.una.val →
      AckRttObservation iR iM eR eM row seg.stamps ack next.rtt valid) ∧
    (next.ecn.timer_hold = true → next.timers.retransmit = seq.FAR →
      ((row.ecn.timer_hold = true ∧ row.ecn.hold_end = seq.FAR) ∨
          (before.timer_hold = true ∧ before.hold_end = seq.FAR)) ∨
        seq.FAR.val ≤ next.now.val + max 1000 next.rtt.rto.val) := by
  have copied : min ack.val (match row.send.fin with
        | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
      max row.send.una.val (row.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits := by
    have ackBound := Nat.min_le_left ack.val (match row.send.fin with
      | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val)
    have startBound := Nat.le_max_left row.send.una.val (row.send.iss.val + 1)
    omega
  have chosen : ((row.send.una < ack) && (ack <= row.send.max)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨advancing, ackMax⟩
  obtain ⟨actual, actualRun, armed, seqEq, sentEq, active, observed, holdSource⟩ := advance_una_inner_retransmit_karn
    iR iM eR eM lwB lwE row ack seg.stamps ece mask ring flightWf sack issLo issHi una advancing ackMax
    maxLim congestion valid bounded copied
  simp only [chosen, ↓reduceIte, actualRun, bind_ok] at run
  obtain rfl := TcpLayerArrive.ok_inj run
  refine ⟨fun part => ?_, ⟨seqEq, sentEq, active⟩, observed, fun held far => ?_⟩
  · rcases TcpEffect.startEceHold_cases before ece actual with ⟨set, -, still⟩ | same
    · rcases TcpEffect.holdEndFrom_cases before (TcpEffect.rtoFromNow actual) with
        own | ⟨older, kept⟩
      · by_cases far : TcpEffect.rtoFromNow actual = seq.FAR
        · exact Or.inr (Or.inl (far_of_rtoFromNow far))
        · exact Or.inl (fun off => far ((set.trans own).symm.trans off))
      · exact Or.inr (Or.inr ⟨still, Or.inr ⟨older, set.trans kept⟩⟩)
    · rw [same]
      rcases armed part with finite | allocated | ⟨after, prior, kept⟩
      · exact Or.inl finite
      · exact Or.inr (Or.inl allocated)
      · exact Or.inr (Or.inr ⟨after, Or.inl ⟨prior, kept⟩⟩)
  · rcases TcpEffect.startEceHold_cases before ece actual with ⟨set, -, -⟩ | same
    · rcases TcpEffect.holdEndFrom_cases before (TcpEffect.rtoFromNow actual) with
        own | ⟨older, kept⟩
      · exact Or.inr (far_of_rtoFromNow ((set.trans own).symm.trans far))
      · exact Or.inl (Or.inr ⟨older, (set.trans kept).symm.trans far⟩)
    · rw [same] at held far ⊢
      exact (holdSource held far).imp_left Or.inl

theorem advancing_ack_stage_kept
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (row next : conn.Conn B E) (ack : U64) (seg : arrive.Seg) (ece : Bool) (before : conn.EcnState)
    (fallback : Result (conn.Conn B E))
    (run : (if (row.send.una < ack) && (ack <= row.send.max) then do
      let advanced ← arrive.Conn.advance_una_inner iR iM eR eM row ack seg.stamps ece
      ok (TcpEffect.startEceHold before ece advanced)
      else fallback) = ok next)
    (mask : ColdMaskSound row) (ring : RingWf lwB row.send_buffer)
    (flightWf : RowFlightWf lwE row)
    (sack : TcpLayerSackInv.RunsInv lwE row.sacked (row.send.una.val + 1) row.send.max.val)
    (issLo : seq.CYCLE.val ≤ row.send.iss.val) (issHi : row.send.iss.val < seq.LIMIT.val)
    (una : row.send.iss.val ≤ row.send.una.val) (ackMax : ack.val ≤ row.send.max.val)
    (maxLim : row.send.max.val ≤ seq.LIMIT.val)
    (congestion : CongestionWf row.congestion row.cc.cubic)
    (valid : (RttProofs.config row.rtt_config).Valid) (bounded : (RttProofs.tcp row.rtt).Bounded)
    (flight : row.send.max.val - row.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    (advancing : row.send.una.val < ack.val) :
    AckKarnKept row next ack := by
  have copied : min ack.val (match row.send.fin with
        | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
      max row.send.una.val (row.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits := by
    have ackBound := Nat.min_le_left ack.val (match row.send.fin with
      | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val)
    have startBound := Nat.le_max_left row.send.una.val (row.send.iss.val + 1)
    omega
  have chosen : ((row.send.una < ack) && (ack <= row.send.max)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨advancing, ackMax⟩
  obtain ⟨actual, actualRun, kept⟩ := advance_una_inner_karn_kept
    iR iM eR eM lwB lwE row ack seg.stamps ece mask ring flightWf sack issLo issHi una advancing ackMax
    maxLim congestion valid bounded copied
  simp only [chosen, ↓reduceIte, actualRun, bind_ok] at run
  obtain rfl := TcpLayerArrive.ok_inj run
  exact kept

theorem advancing_ack_stage_syn
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (row next : conn.Conn B E) (ack : U64) (seg : arrive.Seg) (ece : Bool) (before : conn.EcnState)
    (fallback : Result (conn.Conn B E))
    (run : (if (row.send.una < ack) && (ack <= row.send.max) then do
      let advanced ← arrive.Conn.advance_una_inner iR iM eR eM row ack seg.stamps ece
      ok (TcpEffect.startEceHold before ece advanced)
      else fallback) = ok next)
    (mask : ColdMaskSound row) (ring : RingWf lwB row.send_buffer)
    (flightWf : RowFlightWf lwE row)
    (sack : TcpLayerSackInv.RunsInv lwE row.sacked (row.send.una.val + 1) row.send.max.val)
    (issLo : seq.CYCLE.val ≤ row.send.iss.val) (issHi : row.send.iss.val < seq.LIMIT.val)
    (una : row.send.iss.val ≤ row.send.una.val) (ackMax : ack.val ≤ row.send.max.val)
    (maxLim : row.send.max.val ≤ seq.LIMIT.val)
    (congestion : CongestionWf row.congestion row.cc.cubic)
    (valid : (RttProofs.config row.rtt_config).Valid) (bounded : (RttProofs.tcp row.rtt).Bounded)
    (flight : row.send.max.val - row.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    (advancing : row.send.una.val < ack.val) :
    row.incarnation.send.una = row.incarnation.send.iss →
      ∃ (x : conn.Conn B E) (valid : (RttProofs.config x.incarnation.rtt_config).Valid),
        x.incarnation.rtt_config = row.incarnation.rtt_config ∧
        fictionet_core.rtt.Tcp.begin_data row.incarnation.rtt = ok x.incarnation.rtt ∧
        AckRttObservation iR iM eR eM x seg.stamps ack next.incarnation.rtt valid ∧
          x.now = row.now ∧ x.incarnation.karn = row.incarnation.karn ∧
          x.incarnation.agreed = row.incarnation.agreed ∧
          x.incarnation.send_cold.ts_offset = row.incarnation.send_cold.ts_offset := by
  have copied : min ack.val (match row.send.fin with
        | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
      max row.send.una.val (row.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits := by
    have ackBound := Nat.min_le_left ack.val (match row.send.fin with
      | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val)
    have startBound := Nat.le_max_left row.send.una.val (row.send.iss.val + 1)
    omega
  have chosen : ((row.send.una < ack) && (ack <= row.send.max)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨advancing, ackMax⟩
  obtain ⟨actual, actualRun, syn⟩ := advance_una_inner_syn_observation
    iR iM eR eM lwB lwE row ack seg.stamps ece mask ring flightWf sack issLo issHi una advancing ackMax
    maxLim congestion valid bounded copied
  simp only [chosen, ↓reduceIte, actualRun, bind_ok] at run
  obtain rfl := TcpLayerArrive.ok_inj run
  exact syn

theorem advancing_ack_stage_timers
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (row next : conn.Conn B E) (ack : U64) (seg : arrive.Seg) (ece : Bool) (before : conn.EcnState)
    (fallback : Result (conn.Conn B E))
    (run : (if (row.send.una < ack) && (ack <= row.send.max) then do
      let advanced ← arrive.Conn.advance_una_inner iR iM eR eM row ack seg.stamps ece
      ok (TcpEffect.startEceHold before ece advanced)
      else fallback) = ok next)
    (mask : ColdMaskSound row) (ring : RingWf lwB row.send_buffer)
    (flightWf : RowFlightWf lwE row)
    (sack : TcpLayerSackInv.RunsInv lwE row.sacked (row.send.una.val + 1) row.send.max.val)
    (issLo : seq.CYCLE.val ≤ row.send.iss.val) (issHi : row.send.iss.val < seq.LIMIT.val)
    (una : row.send.iss.val ≤ row.send.una.val) (ackMax : ack.val ≤ row.send.max.val)
    (maxLim : row.send.max.val ≤ seq.LIMIT.val)
    (congestion : CongestionWf row.congestion row.cc.cubic)
    (valid : (RttProofs.config row.rtt_config).Valid) (bounded : (RttProofs.tcp row.rtt).Bounded)
    (flight : row.send.max.val - row.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    (advancing : row.send.una.val < ack.val) :
    AdvanceUnaTimers row next ack ∧ next.timers.idle = row.timers.idle ∧
      next.keep_alive_at = row.keep_alive_at ∧ next.user_timeout_at = row.user_timeout_at ∧
      next.reopen.from_tw = false := by
  have copied : min ack.val (match row.send.fin with
        | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
      max row.send.una.val (row.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits := by
    have ackBound := Nat.min_le_left ack.val (match row.send.fin with
      | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val)
    have startBound := Nat.le_max_left row.send.una.val (row.send.iss.val + 1)
    omega
  have chosen : ((row.send.una < ack) && (ack <= row.send.max)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨advancing, ackMax⟩
  obtain ⟨actual, actualRun, timers⟩ := advance_una_inner_timer_frame iR iM eR eM lwB lwE row ack
    seg.stamps ece mask ring flightWf sack issLo issHi una advancing ackMax maxLim congestion valid bounded copied
  obtain ⟨other, otherRun, _, _, _, _, _, _, _, _, _, _, _, _, now, _, _, _, _, _, _, _,
      _, _, _, idle, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, keepAlive, userTimeout, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, fromTw, _⟩ :=
    advance_una_inner_total_spec iR iM eR eM lwB lwE row ack seg.stamps ece mask ring flightWf sack issLo
      issHi una advancing ackMax maxLim congestion valid bounded copied
  simp only [chosen, ↓reduceIte, actualRun, bind_ok] at run
  obtain rfl := TcpLayerArrive.ok_inj run
  obtain rfl := TcpLayerArrive.ok_inj (otherRun.symm.trans actualRun)
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := timers
  refine ⟨⟨t1, t2, t3, ?_, t5, t6⟩,
    (TcpEffect.eceHoldTimers_others before ece other).2.2.2.trans idle, keepAlive, userTimeout, fromTw⟩
  rcases TcpEffect.startEceHold_cases before ece other with ⟨set, -⟩ | same
  · refine Or.inr (Or.inl ?_)
    have clock : other.now = row.now := now
    rw [← clock]
    exact (TcpEffect.le_holdEndFrom _ _).trans (congrArg UScalar.val set).ge
  · rw [same]
    exact t4

end SyncAck
end TcpLayerTopCloseArriveAckSyncSpec
