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
import TcpLayer.Effect.Conn.ReopenNone
import TcpLayer.Effect.Output.RetransmitTimeout
import TcpLayer.Effect.Alive.UserTimeoutAfterExpiry
import TcpLayer.Effect.Output.BackoffWaitingFirst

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
    (hnodef : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hdue : row.incarnation.timers.retransmit.val ≤ now.val ∧
      row.incarnation.timers.retransmit.val < seq.FAR.val)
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
  let before := TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled row)
  have cleared : conn.Conn.clear_limited_transmit iR iM eR eM
      (TcpLayerRetransmitTimeout.retransmitCancelled row) = ok before :=
    conn.Conn.clear_limited_transmit_eq iR iM eR eM (TcpLayerRetransmitTimeout.retransmitCancelled row)
  have deferred : (before.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) :=
    TcpLayerTopTimersTickRto.clearLimitedTransmit_deferred (TcpLayerRetransmitTimeout.retransmitCancelled row)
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
  have hb1 : ((TcpLayerRetransmitTimeout.advised before).incarnation.cold_mask.val &&&
      conn.COLD_DEFERRED.val) = (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    show ((TcpLayerRetransmitTimeout.coldMask before).val &&& conn.COLD_DEFERRED.val) = _
    unfold TcpLayerRetransmitTimeout.coldMask
    split
    · exact (or_cold_rx_deferred before.incarnation.cold_mask).trans deferred
    · exact deferred
  cases (TcpLayerRetransmitTimeout.retransmit_timeout_effect iR iM eR eM row now row').mp h with
  | listen clear _ _ synRcvd _ listen =>
    obtain rfl := Library.ok_inj (clear.symm.trans cleared)
    obtain ⟨rs, row1, _, hspec, hrow1, hcm0, _, hftw, _⟩ :=
      TcpLayerTopTimersTickRto.passive_back_to_listen_spec iR iM eR eM
        (TcpLayerRetransmitTimeout.advised before)
    rw [hspec] at listen; obtain rfl := ok_inj listen
    right; left
    refine ⟨?_, Or.inr ⟨synRcvd, by rw [hrow1], hcm0, by rw [hrow1]⟩⟩
    rw [hrow1]; unfold probeAnsBit; simp only [hftw, Bool.false_eq_true, ↓reduceIte]
    have sameProbe : (TcpLayerRetransmitTimeout.advised before).incarnation.probe_answered =
        row.incarnation.probe_answered := rfl
    rw [sameProbe]
    cases row.reopen.from_tw <;> simp
  | close clear _ _ _ _ _ _ _ closeRow =>
    obtain rfl := Library.ok_inj (clear.symm.trans cleared)
    obtain ⟨c1, c2, _, c4, c5, c6⟩ := close_row_ticking_zero iR iM eR eM now _ row' closeRow
    exact Or.inr (Or.inl ⟨c1, Or.inl ⟨c2, c4, c5, c6⟩⟩)
  | waitingFirst clear _ _ waiting backoff =>
    obtain rfl := Library.ok_inj (clear.symm.trans cleared)
    unfold output.Conn.backoff_waiting_first at backoff
    rw [TcpLayerTier1.waiting_first_ecn_read, bind_ok] at backoff
    obtain ⟨estimate, expired, backoff⟩ := bind_ok_inv backoff
    obtain ⟨rto, readRto, backoff⟩ := bind_ok_inv backoff
    simp only [lift, bind_ok] at backoff
    let marked : conn.Conn B E := { TcpLayerRetransmitTimeout.advised before with
      incarnation.ecn.reduced_until := TcpLayerTier1.waitingFirstReducedUntil
        (TcpLayerRetransmitTimeout.advised before).send (TcpLayerRetransmitTimeout.synUnacked before)
      incarnation.congestion.recover := before.incarnation.send.una,
      incarnation.send_cold.sack_dups := 0#u8 }
    let deadline := core.num.U64.saturating_add now rto
    let backed : conn.Conn B E :=
      { marked with
        incarnation.rtt := estimate, incarnation.timers.retransmit := deadline,
        incarnation.keep_alive_owed := conn.KeepAlive.No }
    have floor := expiry_floor hcfg hbnd hmin expired
    have positive := rto_ms_pos iR iM eR eM _ rto floor readRto
    have retry := timerReached_sat_add_pos now rto positive
    change (do
      let active ← alive.Conn.idle_on iR iM eR eM backed
      if active then do
        let s1 ← alive.Conn.arm_idle iR iM eR eM backed
        let b1 ← seq.reached s1.incarnation.keep_alive_at now
        if b1 then do
          let s2 ← alive.Conn.owe_keep_alive iR iM eR eM s1 now
          alive.Conn.arm_idle iR iM eR eM s2
        else ok s1
      else ok backed) = ok row' at backoff
    obtain ⟨active, _, finish⟩ := bind_ok_inv backoff
    cases active with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at finish
      obtain rfl := ok_inj finish
      exact Or.inr (Or.inr ⟨rfl, hb1, rfl, ⟨rfl, rfl⟩, rfl, le_refl _, le_refl _, retry⟩)
    | true =>
      simp only [↓reduceIte] at finish
      obtain ⟨ko, ackOwed, ackAt, hko, hda, armed⟩ :=
        TcpLayerTopTimersBackoffIdle.backoff_idle_tail iR iM eR eM backed row' now rfl finish
      have grows : marked.rtt.rto.val ≤ estimate.rto.val := expiry_grows expired
      have hut_marked : utDeadline marked = utDeadline row := by
        have hnlt : ¬ row.incarnation.send.una.val < row.incarnation.send.max.val := by
          have h := congrArg UScalar.val waiting
          change row.incarnation.send.max.val = row.incarnation.send.una.val at h
          omega
        unfold utDeadline
        simp only [marked, before, TcpLayerRetransmitTimeout.advised,
          TcpLayerTopTimersTickRto.clearLimitedTransmit, TcpLayerRetransmitTimeout.retransmitCancelled,
          hnlt, ↓reduceIte]
        rfl
      have cached' : marked.timers.idle.val ≤ min (kaDeadline marked) (utDeadline marked) := by
        rw [hut_marked]; exact cached
      let marked' : conn.Conn B E :=
        { marked with
          incarnation.ack_owed := ackOwed,
          incarnation.timers := { marked.incarnation.timers with ack := ackAt } }
      have idle := (waiting_idle_rearm_owed iR iM eR eM marked' row' estimate deadline now ko
        cached' grows (Or.inl waiting) hko armed).2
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
      exact Or.inr (Or.inr ⟨by unfold probeAnsBit; rw [reopen.1, probe]; rfl, by rw [cold]; exact hb1,
        state, reopen, tw, idle, hackLe, by rw [retransmit]; exact retry⟩)
  | @retransmit _ x _ _ _ _ _ un rto _ _ _ _ _ t clear _ _ outstanding _ _ _ _ refresh expire _ rtoMs rearm =>
    obtain rfl := Library.ok_inj (clear.symm.trans cleared)
    obtain ⟨hm_eq, hcm_def⟩ := refresh_cold_mask_spec iR iM eR eM _ x refresh
    have keep {α : Type} (f : conn.Conn B E → α) := congrArg f hm_eq
    have ht_ge : 1000 ≤ _ := expiry_floor
      (config := x.incarnation.rtt_config) (est := x.incarnation.rtt)
      (by rw [hm_eq]; exact hcfg) (by rw [hm_eq]; exact hbnd) (by rw [hm_eq]; exact hmin) expire
    have hi5_pos := rto_ms_pos iR iM eR eM _ _ ht_ge rtoMs
    have hretx_zero := timerReached_sat_add_pos now rto hi5_pos
    cases rearm with
    | keep _ =>
      exact Or.inr (Or.inr ⟨keep probeAnsBit, hcm_def.trans hb1,
        keep (fun y => y.incarnation.state),
        ⟨keep (fun y => y.reopen), keep (fun y => y.incarnation.tw_at_far)⟩,
        keep (fun y => y.incarnation.timers.time_wait),
        le_of_eq (keep (fun y => timerReached y.incarnation.timers.idle now)),
        le_of_eq (keep (fun y => timerReached y.incarnation.timers.ack now)),
        hretx_zero⟩)
    | arm resumes arm =>
      have unmarked := TcpEffect.marked_clear
        (row := TcpLayerRetransmitTimeout.rearmed before x t un now rto) (hcm_def.trans (hb1.trans hnodef))
      rw [unmarked, TcpEffect.arm_idle_eq] at arm
      obtain rfl := ok_inj arm
      set r_re := TcpLayerRetransmitTimeout.rearmed
        (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled row))
        x t un now rto
      simp only [Bool.and_eq_true] at resumes
      have hho_r : TcpEffect.halfOpenPassive r_re = true := resumes.1
      have hst_re : r_re.incarnation.state = .SynReceived := ((TcpEffect.halfOpenPassive_iff r_re).mp hho_r).1
      have hka_far : TcpEffect.keepAliveAt r_re = seq.FAR := by
        simp only [TcpEffect.keepAliveAt, TcpEffect.keepAliveDue, TcpEffect.eligibleFlag, hst_re]
        split <;> simp
      have hidle_ut : (TcpEffect.idleAt r_re).val = (TcpEffect.userTimeoutAt r_re).val := by
        unfold TcpEffect.idleAt
        rw [hka_far, TcpEffect.lesser_val]
        have hle := TcpLayerTopTimersTickRow.u64_val_le_far (TcpEffect.userTimeoutAt r_re)
        omega
      have hmax64 : U64.max = seq.FAR.val := by
        rw [seq.FAR_val]; simp [U64.max, UScalar.max, U64.numBits]
      have hidle_le : timerReached (TcpEffect.idleAt r_re) now ≤
          timerReached row.incarnation.timers.idle now := by
        by_cases hgt : r_re.incarnation.send.max > r_re.incarnation.send.una
        · have hleft : TcpEffect.resendLeft r_re = false := by
            refine TcpEffect.resendLeft_false ?_ ?_
            · have hun : x.incarnation.send.una = before.incarnation.send.una := keep (fun y => y.incarnation.send.una)
              have his : x.incarnation.send.iss = before.incarnation.send.iss := keep (fun y => y.incarnation.send.iss)
              change (TcpLayerRetransmitTimeout.nextFrom before x).val ≤ x.incarnation.send.una.val
              unfold TcpLayerRetransmitTimeout.nextFrom
              split
              · rename_i atIss; rw [his, hun, atIss]
              · exact le_refl _
            · exact hcm_def.trans (hb1.trans hnodef)
          have counted : r_re.incarnation.retrans.retransmissions = row.incarnation.retrans.retransmissions ∨
              r_re.incarnation.retrans.retransmissions =
                core.num.U8.saturating_add row.incarnation.retrans.retransmissions 1#u8 := by
            have same : r_re.incarnation.retrans.retransmissions = TcpLayerRetransmitTimeout.counted before :=
              keep (fun y => y.incarnation.retrans.retransmissions)
            rw [same]
            unfold TcpLayerRetransmitTimeout.counted
            split
            · exact .inr rfl
            · exact .inl rfl
          have hreads : TcpEffect.userTimeoutReads r_re = TcpEffect.userTimeoutReads row :=
            keep TcpEffect.userTimeoutReads
          have hsent : row.incarnation.send.una.val < row.incarnation.send.max.val := by
            have hun : r_re.incarnation.send.una = row.incarnation.send.una := keep (fun y => y.incarnation.send.una)
            have hmx : r_re.incarnation.send.max = row.incarnation.send.max := keep (fun y => y.incarnation.send.max)
            rw [← hun, ← hmx]; exact hgt
          by_cases reached : row.incarnation.timers.idle.val < seq.FAR.val ∧ row.incarnation.timers.idle.val ≤ now.val
          · exact (timerReached_le _ _).trans_eq (by unfold timerReached; rw [ite_eq_left reached])
          · have least := cached.trans (min_le_right _ _)
            rw [← userTimeoutAt_val_eq_utDeadline] at least
            have later := TcpEffect.idleAt_after_expiry hdue (fun _ => by
              change row.incarnation.timers.idle.val ≤ _ at least
              omega) hho_r hreads hsent counted hleft (fun finite => by
                change (core.num.U64.saturating_add now rto).val < seq.FAR.val at finite
                change now.val < (core.num.U64.saturating_add now rto).val
                have hsat_v := sat_add_val now rto
                omega)
            rw [timerReached_of_not _ _ (fun ⟨finite, now_⟩ => absurd (later finite) (Nat.not_lt.mpr now_))]
            exact Nat.zero_le _
        · have hst_row : row.incarnation.state = .SynReceived :=
            (keep (fun y => y.incarnation.state)).symm.trans hst_re
          have hmax_eq : r_re.incarnation.send.max = row.incarnation.send.max :=
            keep (fun y => y.incarnation.send.max)
          have huna_eq : r_re.incarnation.send.una = row.incarnation.send.una :=
            keep (fun y => y.incarnation.send.una)
          have hiss_eq : r_re.incarnation.send.iss = row.incarnation.send.iss :=
            keep (fun y => y.incarnation.send.iss)
          have hwin_eq : r_re.incarnation.send.window = row.incarnation.send.window :=
            keep (fun y => y.incarnation.send.window)
          have hpa_eq : r_re.incarnation.probe_answered = row.incarnation.probe_answered :=
            keep (fun y => y.incarnation.probe_answered)
          have hums_eq : r_re.settings.user_timeout_ms = row.settings.user_timeout_ms :=
            keep (fun y => y.settings.user_timeout_ms)
          have hkms_eq : r_re.settings.keep_alive_ms = row.settings.keep_alive_ms :=
            keep (fun y => y.settings.keep_alive_ms)
          have hpu_eq : r_re.incarnation.probes_unanswered = row.incarnation.probes_unanswered :=
            keep (fun y => y.incarnation.probes_unanswered)
          have hlh_eq : r_re.incarnation.last_heard = row.incarnation.last_heard :=
            keep (fun y => y.incarnation.last_heard)
          have hkf_eq : r_re.incarnation.keep_alive_from = row.incarnation.keep_alive_from :=
            keep (fun y => y.incarnation.keep_alive_from)
          have hnlt_row : ¬ row.incarnation.send.una.val < row.incarnation.send.max.val := by
            change ¬ r_re.incarnation.send.una.val < r_re.incarnation.send.max.val at hgt
            rw [hmax_eq, huna_eq] at hgt; exact hgt
          have grows : row.rtt.rto.val ≤ t.rto.val := expiry_grows (by
            have hr1 : x.incarnation.rtt_config = row.incarnation.rtt_config :=
              congrArg (fun y => y.incarnation.rtt_config) hm_eq
            have hr2 : x.incarnation.rtt = row.incarnation.rtt :=
              congrArg (fun y => y.incarnation.rtt) hm_eq
            change fictionet_core.rtt.Tcp.expire row.incarnation.rtt_config row.incarnation.rtt _ = ok t
            rwa [← hr1, ← hr2])
          have hrto_le : min row.incarnation.rtt.rto.val seq.FAR.val ≤ (TcpEffect.rtoMs r_re).val := by
            rw [TcpEffect.rtoMs_val]; exact min_le_min grows (le_refl _)
          have hut_le : utDeadline row ≤ (TcpEffect.userTimeoutAt r_re).val := by
            unfold utDeadline TcpEffect.userTimeoutAt
            simp only [TcpEffect.inactive, hst_re, hst_row, Bool.false_eq_true, ↓reduceIte]
            rw [hums_eq, hwin_eq, hpa_eq, huna_eq, hiss_eq, hmax_eq, hkms_eq, hpu_eq, hlh_eq, hkf_eq]
            by_cases hums : row.settings.user_timeout_ms = seq.FAR
            · rw [ite_eq_left hums, ite_eq_left hums]
            · rw [ite_eq_right hums, ite_eq_right hums]
              have hzwp_iff : (((decide (row.incarnation.send.window = 0#u64) &&
                  TcpEffect.answeredFlag row.incarnation.probe_answered) &&
                  decide (row.incarnation.send.una > row.incarnation.send.iss)) = true) ↔
                  (row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes ∧
                    row.incarnation.send.iss.val < row.incarnation.send.una.val) := by
                cases row.incarnation.probe_answered <;> simp [TcpEffect.answeredFlag]
              by_cases hzwp : row.incarnation.send.window = 0#u64 ∧
                  row.incarnation.probe_answered = conn.Answered.Yes ∧
                  row.incarnation.send.iss.val < row.incarnation.send.una.val
              · rw [ite_eq_left hzwp, ite_eq_left (hzwp_iff.mpr hzwp)]
              · rw [ite_eq_right hzwp, ite_eq_right (mt hzwp_iff.mp hzwp)]
                have hgt_row : ¬ row.incarnation.send.max > row.incarnation.send.una := hnlt_row
                rw [ite_eq_right hnlt_row, ite_eq_right hgt_row]
                have hka_iff : (((row.settings.keep_alive_ms != seq.FAR) &&
                    decide (row.incarnation.probes_unanswered ≥ 2#u8)) = true) ↔
                    (row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val) := by
                  simp [bne_iff_ne]
                by_cases hka : row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val
                · rw [ite_eq_left hka, ite_eq_left (hka_iff.mpr hka)]
                  rw [TcpEffect.greater_val, sat_add_val, sat_add_val, hmax64, TcpEffect.min_add_fullLimit]
                  exact max_le_max le_rfl (min_le_min (Nat.add_le_add_left (Nat.succ_le_succ hrto_le) _) le_rfl)
                · rw [ite_eq_right hka, ite_eq_right (mt hka_iff.mp hka)]
          have hle_val : row.incarnation.timers.idle.val ≤ (TcpEffect.idleAt r_re).val := by
            rw [hidle_ut]; exact le_trans (le_trans cached (min_le_right _ _)) hut_le
          unfold timerReached; split_ifs <;> omega
      exact Or.inr (Or.inr ⟨keep probeAnsBit, hcm_def.trans hb1,
        keep (fun y => y.incarnation.state),
        ⟨keep (fun y => y.reopen), keep (fun y => y.incarnation.tw_at_far)⟩,
        keep (fun y => y.incarnation.timers.time_wait),
        hidle_le,
        le_of_eq (keep (fun y => timerReached y.incarnation.timers.ack now)),
        hretx_zero⟩)

end TcpLayerTopTimersBurstRows
