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
  unfold output.Conn.retransmit_timeout at h
  rw [cleared, bind_ok] at h
  obtain ⟨since, _, h⟩ := bind_ok_inv h
  obtain ⟨elapsed, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨settings, r2⟩, select, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have settingsRead : settings = row.settings := by
    split at select <;> exact (Prod.mk.inj (ok_inj select)).1.symm
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  obtain ⟨count, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨b1, advised, advOwed, settingsNow, reportsNow⟩, advice, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have adviceRead : (b1.val &&& conn.COLD_DEFERRED.val) =
      (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧ settingsNow = settings := by
    split at advice
    · obtain ⟨⟨mask, b, s, reports⟩, marked, tail⟩ := bind_ok_inv advice
      have same := ok_inj tail
      have sameMask : b1 = mask := ((Prod.mk.inj same).1).symm
      have sameSettings : settingsNow = s := (congrArg (fun v => v.2.2.2.1) same).symm
      rw [sameMask, sameSettings]
      split at marked
      · have h := ok_inj marked
        rw [← (Prod.mk.inj h).1]
        exact ⟨deferred, (congrArg (fun v => v.2.2.1) h).symm⟩
      · simp only [lift, bind_ok] at marked
        obtain ⟨_, _, marked⟩ := bind_ok_inv marked
        obtain ⟨_, _, marked⟩ := bind_ok_inv marked
        have h := ok_inj marked
        rw [← (Prod.mk.inj h).1]
        exact ⟨(or_cold_rx_deferred before.incarnation.cold_mask).trans deferred,
          (congrArg (fun v => v.2.2.1) h).symm⟩
    · have h := ok_inj advice
      rw [← (Prod.mk.inj h).1]
      exact ⟨deferred, (congrArg (fun v => v.2.2.2.1) h).symm⟩
  obtain ⟨hb1, settingsNowRead⟩ := adviceRead
  have sameSettings := settingsNowRead.trans settingsRead
  split at h
  · obtain ⟨⟨s, b3⟩, hsb3, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hst : s = row.incarnation.state ∧ b3 = (match row.incarnation.state with | .SynReceived => true | _ => false) := by
      cases hs : row.incarnation.state <;> rw [show before.incarnation.state = _ from hs] at hsb3 <;>
        exact ⟨(Prod.mk.inj (ok_inj hsb3)).1.symm, (Prod.mk.inj (ok_inj hsb3)).2.symm⟩
    obtain ⟨hs_eq, hb3_eq⟩ := hst
    subst hs_eq
    obtain ⟨hasSaved, savedRun, h⟩ := bind_ok_inv h
    split at h
    · rename_i hrtw
      have savedFlag : hasSaved = true := by simp only [Bool.and_eq_true] at hrtw; exact hrtw.2
      have hftw : row.reopen.from_tw = true := by
        simp only [Bool.and_eq_true] at hrtw; exact hrtw.1.2
      have actualSaved : ∃ saved, row.reopen.saved = some saved := by
        subst hasSaved
        rewrite [conn.ReopenState.has_saved_eq] at savedRun
        change (match row.reopen.saved with | none => _ | some _ => _) = _ at savedRun
        cases present : row.reopen.saved with
        | none => simp [present] at savedRun
        | some sv => exact ⟨sv, rfl⟩
      obtain ⟨saved, present⟩ := actualSaved
      let restoring : conn.Conn B E := { before with
        incarnation.state := row.incarnation.state,
        incarnation.cold_mask := b1,
        incarnation.retrans.retransmissions := count,
        incarnation.retrans.r1_advised := advised,
        incarnation.retrans.negative_advice_owed := advOwed,
        settings := settingsNow,
        reports := reportsNow }
      obtain ⟨mask, hspec, _⟩ :=
        TcpLayerTopTimersTickRto.restore_time_wait_spec iR iM eR eM restoring saved present
      unfold arrive.Conn.restore_time_wait_at at h
      erw [hspec, bind_ok] at h
      obtain ⟨b4, _, h⟩ := bind_ok_inv h
      let restored : conn.Conn B E :=
        { TcpLayerTopTimersTickRto.timeWaitRestoreRow restoring saved with
          incarnation.cold_mask := mask, changed := true }
      have hpa_lt : probeAnsBit restored < probeAnsBit row := by
        unfold restored probeAnsBit TcpLayerTopTimersTickRto.timeWaitRestoreRow
        simp only [conn.ReopenState.NONE_eq, hftw, Bool.false_eq_true, ↓reduceIte]
        cases saved.probe_answered <;> cases row.incarnation.probe_answered <;> decide
      split at h
      · obtain ⟨c1, _, _, _, _, _⟩ := close_row_ticking_zero iR iM eR eM now _ row' h
        exact Or.inl (Nat.lt_of_le_of_lt c1 hpa_lt)
      · obtain rfl := ok_inj h
        exact Or.inl hpa_lt
    · obtain ⟨b4, hb4, h⟩ := bind_ok_inv h
      have hb4_eq : b4 = (match row.incarnation.state with | .SynReceived => true | _ => false) := by
        cases hs : row.incarnation.state <;> rw [show before.incarnation.state = _ from hs] at hb4 <;> exact (ok_inj hb4).symm
      obtain ⟨⟨o, b5⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      split at h
      · rename_i hlsn
        have hsr : row.incarnation.state = conn.State.SynReceived := by
          simp only [Bool.and_eq_true] at hlsn
          rw [hb4_eq] at hlsn
          cases hs : row.incarnation.state <;> simp [hs] at hlsn
          rfl
        obtain ⟨rs, row1, _, hspec, hrow1, hcm0, _, hftw, _⟩ :=
          TcpLayerTopTimersTickRto.listen_again_spec iR iM eR eM _
        rw [hspec] at h; obtain rfl := ok_inj h
        right; left
        refine ⟨?_, Or.inr ⟨hsr, by rw [hrow1], hcm0, by rw [hrow1]⟩⟩
        rw [hrow1]; unfold probeAnsBit; simp only [hftw, Bool.false_eq_true, ↓reduceIte]
        have sameProbe : before.incarnation.probe_answered = row.incarnation.probe_answered := rfl
        rw [sameProbe]
        cases row.reopen.from_tw <;> simp
      · obtain ⟨r1, _, h⟩ := bind_ok_inv h
        obtain ⟨r3, _, h⟩ := bind_ok_inv h
        obtain ⟨r4, _, h⟩ := bind_ok_inv h
        obtain ⟨r5, _, h⟩ := bind_ok_inv h
        obtain ⟨c1, c2, _, c4, c5, c6⟩ := close_row_ticking_zero iR iM eR eM now _ row' h
        exact Or.inr (Or.inl ⟨c1, Or.inl ⟨c2, c4, c5, c6⟩⟩)
  · split at h
    · obtain ⟨ecn, _, h⟩ := bind_ok_inv h
      obtain ⟨estimate, expired, h⟩ := bind_ok_inv h
      obtain ⟨rto, readRto, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok, sameSettings] at h
      let marked : conn.Conn B E := { before with
        incarnation.cold_mask := b1
        incarnation.retrans.retransmissions := count
        incarnation.retrans.r1_advised := advised
        incarnation.retrans.negative_advice_owed := advOwed
        incarnation.ecn.reduced_until := ecn
        incarnation.congestion.recover := before.incarnation.send.una
        reports := reportsNow }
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
            let s2 ← alive.Conn.keep_alive_due iR iM eR eM s1 now
            alive.Conn.arm_idle iR iM eR eM s2
          else ok s1
        else ok backed) = ok row' at h
      obtain ⟨active, _, finish⟩ := bind_ok_inv h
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
    · obtain ⟨r1, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨i1, i2⟩, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨a, c, b3, c1⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      obtain ⟨self1, href, h⟩ := bind_ok_inv h
      obtain ⟨hm_eq, hcm_def⟩ := refresh_cold_mask_spec iR iM eR eM _ self1 href
      obtain ⟨t, ht, h⟩ := bind_ok_inv h
      obtain ⟨i3, _, h⟩ := bind_ok_inv h
      obtain ⟨i4, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨i5, hi5, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      obtain rfl := ok_inj h
      have ht_ge : 1000 ≤ t.rto.val := expiry_floor
        (config := self1.incarnation.rtt_config) (est := self1.incarnation.rtt)
        (by rw [hm_eq]; exact hcfg) (by rw [hm_eq]; exact hbnd) (by rw [hm_eq]; exact hmin) ht
      have hi5_pos : 0 < i5.val := rto_ms_pos iR iM eR eM _ i5 ht_ge hi5
      exact Or.inr (Or.inr ⟨by unfold probeAnsBit; rw [hm_eq], hcm_def.trans hb1, by rw [hm_eq], ⟨by rw [hm_eq], by rw [hm_eq]⟩,
        by rw [hm_eq], by rw [hm_eq], by rw [hm_eq],
        timerReached_sat_add_pos now i5 hi5_pos⟩)

end TcpLayerTopTimersBurstRows
