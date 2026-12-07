import RttProofs
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.BackoffIdle
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.Rows.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Effect.Alive.IdleDue
import TcpLayer.Effect.Alive.KeepAliveDue
import TcpLayer.Lemmas.Timers.Burst.Sent.Bits
import TcpLayer.Lemmas.Timers.Burst.Rows.ArmIdleWithFar
import TcpLayer.Lemmas.Timers.Burst.Rows.CloseRowTicking
import TcpLayer.Effect.Conn.ReopenStateHasSaved
import TcpLayer.Effect.Conn.ReopenNone
import TcpLayer.Effect.Output.RetransmitTimeout
import TcpLayer.Effect.Output.BackoffWaitingFirst
import TcpLayer.Effect.Arrive.RestoreTimeWaitAt

/-! # `retransmit_timeout` does not raise a row's burst measure

`retransmit_timeout_burst`: one retransmission timeout leaves the row's burst
measure no higher. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false
open TcpLayerTopTimersBurstSent (sat_add_val timerReached_of_not timerReached_far timerReached_sat_add_pos)

namespace TcpLayerTopTimersBurstRows

theorem retransmit_timeout_burst {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row row' : conn.Conn B E)
    (hcfg : (RttProofs.config row.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp row.incarnation.rtt).Bounded)
    (hmin : 1000 ≤ row.incarnation.rtt_config.minimum.val)
    (hcap : ∀ cap, (RttProofs.config row.rtt_config).maximum = some cap → row.rtt.rto.val ≤ cap)
    (cached : row.timers.idle.val ≤ min (kaDeadline row) (utDeadline row))
    (h : output.Conn.retransmit_timeout iR iM eR eM row now = ok row') :
    probeAnsBit row' < probeAnsBit row ∨
    (probeAnsBit row' ≤ probeAnsBit row ∧
     ((tickingCount now row' = 0 ∧ (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
       row'.incarnation.state = conn.State.Closed ∧ row'.incarnation.timers = conn.Timers.NONE) ∨
      (row.incarnation.state = conn.State.SynReceived ∧ row'.incarnation.state = conn.State.Listen ∧
       (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
       row'.incarnation.timers = conn.Timers.NONE))) ∨
    (probeAnsBit row' = probeAnsBit row ∧
     row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val = row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val ∧
     row'.incarnation.state = row.incarnation.state ∧
     (row'.reopen = row.reopen ∧ row'.incarnation.tw_at_far = row.incarnation.tw_at_far) ∧
     row'.incarnation.timers.time_wait = row.incarnation.timers.time_wait ∧
     timerReached row'.incarnation.timers.idle now ≤ timerReached row.incarnation.timers.idle now ∧
     timerReached row'.incarnation.timers.ack now ≤ timerReached row.incarnation.timers.ack now ∧
     timerReached row'.incarnation.timers.retransmit now = 0) := by
  let before := TcpLayerTopTimersTickRto.clearLimitedTransmit row
  have cleared : conn.Conn.clear_limited_transmit iR iM eR eM row = ok before :=
    TcpLayerTopTimersTickRto.clearLimitedTransmit_run iR iM eR eM row
  have deferred : (before.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) :=
    TcpLayerTopTimersTickRto.clearLimitedTransmit_deferred row
  have expiry_floor {config : fictionet_core.rtt.TcpConfig} {est afterExpiry : fictionet_core.rtt.Tcp}
      {syn : Bool} (valid : (RttProofs.config config).Valid)
      (bounded : (RttProofs.tcp est).Bounded) (floor : 1000 ≤ config.minimum.val)
      (expired : fictionet_core.rtt.Tcp.expire config est syn = ok afterExpiry) :
      1000 ≤ afterExpiry.rto.val := by
    have estimate := RttProofs.tcp_expire_spec config est syn valid bounded
    rw [expired] at estimate
    have readback : RttProofs.tcp afterExpiry =
        RttSpec.FiniteTcp.expire ⟨RttProofs.config config, valid⟩ (RttProofs.tcp est) syn := by
      simpa using estimate
    rw [RttFacts.expire_eq] at readback
    change 1000 ≤ (RttProofs.tcp afterExpiry).rto
    rw [readback]
    dsimp only
    have floorStable : 1000 ≤ (RttProofs.config config).minimum := floor
    have clockLimit : 1000 ≤ RttSpec.clockLimit := by unfold RttSpec.clockLimit; decide
    cases cap : (RttProofs.config config).maximum with
    | none => simp only [cap]; omega
    | some value =>
      simp only [cap]
      have lower : (RttProofs.config config).minimum ≤ value := by
        have limits := valid.2.2
        simp [cap] at limits
        exact limits.1.trans limits.2.2
      omega
  have expiry_grows {after : fictionet_core.rtt.Tcp} {syn : Bool}
      (expired : fictionet_core.rtt.Tcp.expire row.rtt_config row.rtt syn = ok after) :
      row.rtt.rto.val ≤ after.rto.val := by
    have run := RttProofs.tcp_expire_spec row.rtt_config row.rtt syn hcfg hbnd
    rw [expired] at run
    have exactRtt : RttProofs.tcp after =
        RttSpec.FiniteTcp.expire ⟨RttProofs.config row.rtt_config, hcfg⟩ (RttProofs.tcp row.rtt) syn := by
      simpa using run
    have clock : row.rtt.rto.val ≤ RttSpec.clockLimit := hbnd.1
    change (RttProofs.tcp row.rtt).rto ≤ (RttProofs.tcp after).rto
    rw [exactRtt, RttFacts.expire_eq]
    dsimp only
    have backoff : (RttProofs.tcp row.rtt).rto ≤
        max (RttProofs.config row.rtt_config).minimum (2 * (RttProofs.tcp row.rtt).rto) := by
      apply le_trans _ (le_max_right _ _)
      rw [Nat.two_mul]
      exact Nat.le_add_right _ _
    cases maximum : (RttProofs.config row.rtt_config).maximum with
    | none => exact le_min clock backoff
    | some cap => exact le_min clock (le_min (hcap cap maximum) backoff)
  have hb1 : ((TcpEffect.retransColdMask before).val &&& conn.COLD_DEFERRED.val) =
      (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    unfold TcpEffect.retransColdMask
    split
    · exact (or_cold_rx_deferred before.incarnation.cold_mask).trans deferred
    · exact deferred
  have finish_armed : ∀ (syn : Bool) (estimate : fictionet_core.rtt.Tcp) (rto : U64),
      fictionet_core.rtt.Tcp.expire row.rtt_config row.rtt syn = ok estimate →
      conn.Conn.rto_ms iR iM eR eM
        (TcpEffect.backoffPreRto (TcpEffect.retransAged before) syn estimate) = ok rto →
      (do
        let s1 ← alive.Conn.arm_idle iR iM eR eM
          (TcpEffect.backoffArmed (TcpEffect.retransAged before) now syn estimate rto)
        let b1 ← seq.reached s1.incarnation.keep_alive_at now
        if b1 then do
          let s2 ← alive.Conn.keep_alive_due iR iM eR eM s1 now
          alive.Conn.arm_idle iR iM eR eM s2
        else ok s1) = ok row' →
      probeAnsBit row' < probeAnsBit row ∨
      (probeAnsBit row' ≤ probeAnsBit row ∧
       ((tickingCount now row' = 0 ∧ (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
         row'.incarnation.state = conn.State.Closed ∧ row'.incarnation.timers = conn.Timers.NONE) ∨
        (row.incarnation.state = conn.State.SynReceived ∧ row'.incarnation.state = conn.State.Listen ∧
         (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
         row'.incarnation.timers = conn.Timers.NONE))) ∨
      (probeAnsBit row' = probeAnsBit row ∧
       row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val = row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val ∧
       row'.incarnation.state = row.incarnation.state ∧
       (row'.reopen = row.reopen ∧ row'.incarnation.tw_at_far = row.incarnation.tw_at_far) ∧
       row'.incarnation.timers.time_wait = row.incarnation.timers.time_wait ∧
       timerReached row'.incarnation.timers.idle now ≤ timerReached row.incarnation.timers.idle now ∧
       timerReached row'.incarnation.timers.ack now ≤ timerReached row.incarnation.timers.ack now ∧
       timerReached row'.incarnation.timers.retransmit now = 0) := by
    intro syn estimate rto expired readRto finish
    let marked : conn.Conn B E :=
      { TcpEffect.retransAged before with
        incarnation.congestion.recover := before.incarnation.send.una,
        incarnation.ecn.reduced_until :=
          TcpEffect.backoffReducedUntil (TcpEffect.retransAged before) syn }
    let deadline := core.num.U64.saturating_add now rto
    let backed : conn.Conn B E :=
      TcpEffect.backoffArmed (TcpEffect.retransAged before) now syn estimate rto
    have floor := expiry_floor hcfg hbnd hmin expired
    have positive := rto_ms_pos iR iM eR eM _ rto floor readRto
    have retry := timerReached_sat_add_pos now rto positive
    obtain ⟨ko, ackOwed, ackAt, hko, hda, armed⟩ :=
      TcpLayerTopTimersBackoffIdle.backoff_idle_tail iR iM eR eM backed row' now rfl finish
    have grows : marked.rtt.rto.val ≤ estimate.rto.val := expiry_grows expired
    have cached' : marked.timers.idle.val ≤ min (kaDeadline marked) (utDeadline marked) := cached
    let marked' : conn.Conn B E :=
      { marked with
        incarnation.ack_owed := ackOwed,
        incarnation.timers := { marked.incarnation.timers with ack := ackAt } }
    have idle := (waiting_idle_rearm_owed iR iM eR eM marked' row' estimate deadline now ko
      cached' grows hko armed).2
    obtain ⟨state, cold, reopen, probe, _, _, _, _, _, _, _, tw, retransmit, ack, _, _, _, _, _⟩ :=
      arm_idle_spec_with_far iR iM eR eM _ row' armed
    have hackLe : timerReached row'.incarnation.timers.ack now ≤
        timerReached row.incarnation.timers.ack now := by
      rw [ack]
      rcases hda.timer_cases with hfar | hsame
      · change timerReached ackAt now ≤ _
        rw [show ackAt = seq.FAR from hfar, timerReached_far]
        exact Nat.zero_le _
      · change timerReached ackAt now ≤ _
        rw [show ackAt = row.incarnation.timers.ack from hsame]
    exact Or.inr (Or.inr ⟨by unfold probeAnsBit; rw [reopen.1, probe], by rw [cold]; exact hb1,
      state, reopen, tw, idle, hackLe, by rw [retransmit]; exact retry⟩)
  match (TcpEffect.retransmit_timeout_effect iR iM eR eM row now row').mp h with
  | .restore_time_wait (clear_ok := hclr) (from_tw := hftw) (has_saved := savedRun)
      (restore_ok := hrest) .. =>
    rw [cleared, Result.ok.injEq] at hclr
    subst hclr
    have actualSaved : ∃ saved, before.reopen.saved = some saved := by
      rewrite [conn.ReopenState.has_saved_eq] at savedRun
      change (match before.reopen.saved with | none => _ | some _ => _) = _ at savedRun
      cases present : before.reopen.saved with
      | none => simp [present] at savedRun
      | some sv => exact ⟨sv, rfl⟩
    obtain ⟨saved, present⟩ := actualSaved
    obtain ⟨mask, hspec, _⟩ :=
      TcpLayerTopTimersTickRto.restore_time_wait_spec iR iM eR eM (TcpEffect.retransAged before) saved present
    let restored : conn.Conn B E :=
      { TcpLayerTopTimersTickRto.timeWaitRestoreRow (TcpEffect.retransAged before) saved with
        incarnation.cold_mask := mask, changed := true }
    have fromTimeWait : row.reopen.from_tw = true := hftw
    have hpa_lt : probeAnsBit restored < probeAnsBit row := by
      unfold restored probeAnsBit TcpLayerTopTimersTickRto.timeWaitRestoreRow
      simp only [conn.ReopenState.NONE_eq, fromTimeWait, Bool.false_eq_true, ↓reduceIte]
      cases saved.probe_answered <;> cases row.incarnation.probe_answered <;> decide
    cases (TcpEffect.restore_time_wait_at_effect iR iM eR eM (TcpEffect.retransAged before) now row').mp hrest with
    | keep restore_ok _ =>
      rw [hspec] at restore_ok
      obtain rfl := ok_inj restore_ok
      exact Or.inl hpa_lt
    | due restore_ok _ close_ok =>
      rw [hspec] at restore_ok
      obtain rfl := ok_inj restore_ok
      obtain ⟨c1, _, _, _, _, _⟩ := close_row_ticking_zero iR iM eR eM now _ row' close_ok
      exact Or.inl (Nat.lt_of_le_of_lt c1 hpa_lt)
  | .listen_again (clear_ok := hclr) (syn_recv := hsr) (listen_ok := hlis) .. =>
    rw [cleared, Result.ok.injEq] at hclr
    subst hclr
    obtain ⟨rs, row1, _, hspec, hrow1, hcm0, _, hftw, _⟩ :=
      TcpLayerTopTimersTickRto.listen_again_spec iR iM eR eM (TcpEffect.retransAged before)
    rw [hspec] at hlis
    obtain rfl := ok_inj hlis
    right; left
    refine ⟨?_, Or.inr ⟨hsr, by rw [hrow1], hcm0, by rw [hrow1]⟩⟩
    rw [hrow1]; unfold probeAnsBit; simp only [hftw, Bool.false_eq_true, ↓reduceIte]
    have sameProbe : (TcpEffect.retransAged before).incarnation.probe_answered = row.incarnation.probe_answered := rfl
    rw [sameProbe]
    cases row.reopen.from_tw <;> simp
  | .abort_close (clear_ok := hclr) (close_ok := hcls) .. =>
    rw [cleared, Result.ok.injEq] at hclr
    subst hclr
    obtain ⟨c1, c2, _, c4, c5, c6⟩ := close_row_ticking_zero iR iM eR eM now _ row' hcls
    exact Or.inr (Or.inl ⟨c1, Or.inl ⟨c2, c4, c5, c6⟩⟩)
  | .backoff_waiting_first (clear_ok := hclr) (backoff_ok := hbwf) .. =>
    rw [cleared, Result.ok.injEq] at hclr
    subst hclr
    match (TcpEffect.backoff_waiting_first_effect iR iM eR eM
        (TcpEffect.retransAged before) now _ row').mp hbwf with
    | .idle_off (expire_ok := expired) (rto_ok := readRto) .. =>
      have floor := expiry_floor hcfg hbnd hmin expired
      have positive := rto_ms_pos iR iM eR eM _ _ floor readRto
      have retry := timerReached_sat_add_pos now _ positive
      exact Or.inr (Or.inr ⟨rfl, hb1, rfl, ⟨rfl, rfl⟩, rfl, le_refl _, le_refl _, retry⟩)
    | .idle_quiet (expire_ok := expired) (rto_ok := readRto)
        (arm1_ok := harm1) (ka_not_due := hka_not) .. =>
      exact finish_armed _ _ _ expired readRto (by
        rw [harm1, bind_ok, hka_not, bind_ok]
        simp only [Bool.false_eq_true, ↓reduceIte])
    | .idle_keep_alive (expire_ok := expired) (rto_ok := readRto)
        (arm1_ok := harm1) (ka_due := hka_due) (ka_ok := hka_ok) (arm2_ok := harm2) .. =>
      exact finish_armed _ _ _ expired readRto (by
        rw [harm1, bind_ok, hka_due, bind_ok]
        simp only [↓reduceIte, hka_ok, bind_ok]
        exact harm2)
  | .retransmit (self2 := self1) (rto := i5) (t := t) (clear_ok := hclr)
      (refresh_ok := href) (expire_ok := ht) (rto_ok := hi5) .. =>
    rw [cleared, Result.ok.injEq] at hclr
    subst hclr
    obtain ⟨hm_eq, hcm_def⟩ := refresh_cold_mask_spec iR iM eR eM _ self1 href
    have ht_ge : 1000 ≤ t.rto.val := expiry_floor
      (config := self1.incarnation.rtt_config) (est := self1.incarnation.rtt)
      (by rw [hm_eq]; exact hcfg) (by rw [hm_eq]; exact hbnd) (by rw [hm_eq]; exact hmin) ht
    have hi5_pos : 0 < i5.val := rto_ms_pos iR iM eR eM _ i5 ht_ge hi5
    exact Or.inr (Or.inr ⟨by unfold probeAnsBit; rw [hm_eq], hcm_def.trans hb1, by rw [hm_eq],
      ⟨by rw [hm_eq], by rw [hm_eq]⟩, by rw [hm_eq], by rw [hm_eq], by rw [hm_eq],
      timerReached_sat_add_pos now i5 hi5_pos⟩)

end TcpLayerTopTimersBurstRows
