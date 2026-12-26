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
import TcpLayer.Lemmas.Timers.Burst.Rows.CloseRowBurstLe
import TcpLayer.Lemmas.Timers.Burst.Rows.CloseRowTicking
import TcpLayer.Lemmas.Timers.Burst.Rows.IdleDueBurst
import TcpLayer.Lemmas.Timers.Burst.Rows.RetransmitTimeoutBurst
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Effect.Conn.TimeWaitDue
import TcpLayer.Effect.Output.Tick

/-! # The retransmission stage of `tick` and the row's burst measure

`tick_retransmit_burst`: after `idle_due`, the retransmission timeout answers a
probe the row owed, closes the row, sends it back to LISTEN, or keeps its state
and leaves no timer counted more than before. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false
open TcpLayerTopTimersBurstSent (sat_add_val timerReached_of_not timerReached_far timerReached_sat_add_pos)

namespace TcpLayerTopTimersBurstRows

/-- What the retransmission stage of `tick` leaves of the row's burst. -/
theorem tick_retransmit_burst {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row self1 self2 : conn.Conn B E) {b2 : Bool}
    (hnodef : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hka_le : row.incarnation.keep_alive_from.val ≤ now.val)
    (hidle : IdleDeadlineOk row)
    (hcfg : (RttProofs.config row.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp row.incarnation.rtt).Bounded)
    (hmin : 1000 ≤ row.incarnation.rtt_config.minimum.val)
    (hcap : ∀ cap, (RttProofs.config row.rtt_config).maximum = some cap → row.rtt.rto.val ≤ cap)
    (ordered : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (hidle_due : alive.Conn.idle_due iR iM eR eM (TcpEffect.tickOwedRow row now) now = ok (false, self1))
    (hb2 : seq.reached self1.incarnation.timers.retransmit now = ok b2)
    (hret : TcpEffect.TickRetransRun iR iM eR eM self1 now self2) :
    probeAnsBit self2 < probeAnsBit self1 ∨
    (probeAnsBit self2 ≤ probeAnsBit self1 ∧
     (((self2.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
       self2.incarnation.state = .Closed ∧ self2.incarnation.timers = conn.Timers.NONE ∧
       timerReached row.incarnation.timers.retransmit now = 1) ∨
      (row.incarnation.state = .SynReceived ∧ self2.incarnation.state = .Listen ∧
       (self2.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
       self2.incarnation.timers = conn.Timers.NONE ∧
       timerReached row.incarnation.timers.retransmit now = 1))) ∨
    (probeAnsBit self2 = probeAnsBit self1 ∧
     (self2.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
     self2.incarnation.state = row.incarnation.state ∧
     (self2.reopen = row.reopen ∧ self2.incarnation.tw_at_far = row.incarnation.tw_at_far) ∧
     self2.incarnation.timers.time_wait = row.incarnation.timers.time_wait ∧
     timerReached self2.incarnation.timers.idle now = 0 ∧
     timerReached self2.incarnation.timers.ack now ≤ timerReached row.incarnation.timers.ack now ∧
     timerReached self2.incarnation.timers.retransmit now ≤ timerReached row.incarnation.timers.retransmit now ∧
     (b2 = true → timerReached self2.incarnation.timers.retransmit now = 0 ∧ timerReached row.incarnation.timers.retransmit now = 1) ∧
     (b2 = false → self2 = self1)) := by
  obtain ⟨_, _, id_nc⟩ := idle_due_burst iR iM eR eM now (TcpEffect.tickOwedRow row now)
    self1 false hka_le hidle hidle_due
  obtain ⟨_, s1_rtt, s1_rcfg, s1_cm, s1_st, s1_reo, s1_tw, s1_ret, s1_ack, s1_id0, _, s1_cached⟩ := id_nc rfl
  have s1Iss : HasFourTuple self1.state → self1.send.iss.val ≤ self1.send.una.val := by
    change HasFourTuple self1.incarnation.state →
      self1.incarnation.send.iss.val ≤ self1.incarnation.send.una.val
    rw [s1_st, idle_due_send hidle_due]
    exact hidle.2.2.2.2
  have s1_ordered : self1.incarnation.send.next.val ≤ self1.incarnation.send.max.val := by
    rw [idle_due_send hidle_due]; exact ordered
  have hb2_of : ∀ {b : Bool}, seq.reached self1.incarnation.timers.retransmit now = ok b → b2 = b :=
    fun h0 => ok_inj (hb2.symm.trans h0)
  have hret1_of : b2 = true → timerReached row.incarnation.timers.retransmit now = 1 := by
    intro hb2t
    have hr := (TcpLayerTier1.reached_iff self1.incarnation.timers.retransmit now true (hb2t ▸ hb2)).1 rfl
    rw [s1_ret] at hr; unfold timerReached; simp [hr.1, hr.2]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, _, hself2⟩ | ⟨rfl, held, deadline, reduced, ready, due, hready, hdue, hself2⟩ :
      (b2 = false ∧ self2 = self1) ∨
      (b2 = true ∧ (decide (self1.incarnation.send.max = self1.incarnation.send.una) &&
          self1.incarnation.ecn.timer_hold) = false ∧
        output.Conn.retransmit_timeout iR iM eR eM self1 now = ok self2) ∨
      (b2 = true ∧ (decide (self1.incarnation.send.max = self1.incarnation.send.una) &&
          self1.incarnation.ecn.timer_hold) = true ∧
        ∃ deadline reduced ready due,
          conn.Conn.refresh_cold_mask iR iM eR eM
            (TcpEffect.tickEcnReleased self1 deadline reduced) = ok ready ∧
          seq.reached deadline now = ok due ∧
          (if due then output.Conn.retransmit_timeout iR iM eR eM ready now else ok ready) =
            ok self2) := by
    match hret with
    | .not_due h0 => exact Or.inl ⟨hb2_of h0, rfl⟩
    | .timeout h0 hecn hto => exact Or.inr (Or.inl ⟨hb2_of h0, hecn, hto⟩)
    | .ecn_hold_none h0 hecn _ _ hrefresh =>
      exact Or.inr (Or.inr ⟨hb2_of h0, hecn, _, _, _, false, hrefresh,
        TcpLayerTier1.reached_far now, rfl⟩)
    | .ecn_hold_deferred_wait h0 hecn _ _ hretry hrefresh =>
      exact Or.inr (Or.inr ⟨hb2_of h0, hecn, _, _, _, false, hrefresh, hretry, rfl⟩)
    | .ecn_hold_deferred_due h0 hecn _ _ hretry _ hrefresh hto =>
      exact Or.inr (Or.inr ⟨hb2_of h0, hecn, _, _, _, true, hrefresh, hretry, hto⟩)
  · exact Or.inr (Or.inr ⟨rfl, by rw [s1_cm]; exact hnodef, s1_st, s1_reo, s1_tw, s1_id0, s1_ack,
      by rw [s1_ret], (fun hc => by cases hc), (fun _ => rfl)⟩)
  · have hret1 := hret1_of rfl
    have hs1_cfg : (RttProofs.config self1.incarnation.rtt_config).Valid ∧
        (RttProofs.tcp self1.incarnation.rtt).Bounded ∧ 1000 ≤ self1.incarnation.rtt_config.minimum.val := by
      rw [s1_rtt, s1_rcfg]; exact ⟨hcfg, hbnd, hmin⟩
    have hs1_cap (cap : Nat)
        (configured : (RttProofs.config self1.rtt_config).maximum = some cap) :
        self1.rtt.rto.val ≤ cap := by
      change (RttProofs.config self1.incarnation.rtt_config).maximum = some cap at configured
      change self1.incarnation.rtt.rto.val ≤ cap
      rw [s1_rcfg] at configured
      rw [s1_rtt]
      exact hcap cap configured
    rcases retransmit_timeout_burst iR iM eR eM now self1 self2
        hs1_cfg.1 hs1_cfg.2.1 hs1_cfg.2.2 hs1_cap s1_ordered (.of_cached s1Iss s1_cached) (by rw [s1_cm]; exact hnodef)
        ((TcpLayerTier1.reached_iff _ now true hb2).1 rfl) hself2 with
      hlt | ⟨hle, ⟨_, hcm0, hcl0, htim0⟩ | ⟨hsr, hlsn, hcm0, htim0⟩⟩ |
        ⟨rp, rcm, rst, rreo, rtw, rid, rack, rret0⟩
    · exact Or.inl hlt
    · exact Or.inr (Or.inl ⟨hle, Or.inl ⟨hcm0, hcl0, htim0, hret1⟩⟩)
    · exact Or.inr (Or.inl ⟨hle, Or.inr ⟨s1_st.symm.trans hsr, hlsn, hcm0, htim0, hret1⟩⟩)
    · exact Or.inr (Or.inr ⟨rp, by rw [rcm, s1_cm]; exact hnodef, rst.trans s1_st, ⟨rreo.1.trans s1_reo.1, rreo.2.trans s1_reo.2⟩,
        rtw.trans s1_tw, Nat.eq_zero_of_le_zero (s1_id0 ▸ rid), le_trans rack s1_ack,
        by rw [rret0]; exact Nat.zero_le _, (fun _ => ⟨rret0, hret1⟩), (fun hc => by cases hc)⟩)
  · -- The hold release restores a retained deadline and runs it when due.
    have hret1 := hret1_of rfl
    obtain ⟨hm_eq, hcm⟩ := refresh_cold_mask_spec iR iM eR eM _ ready hready
    have readyDeadline : ready.incarnation.timers.retransmit = deadline := by rw [hm_eq]
    have readyDue : seq.reached ready.incarnation.timers.retransmit now = ok due := by
      rwa [readyDeadline]
    cases due with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hself2
      obtain rfl := ok_inj hself2
      have waiting : timerReached ready.incarnation.timers.retransmit now = 0 := by
        apply timerReached_of_not
        intro hr
        have := (TcpLayerTier1.reached_iff _ now false readyDue).2 ⟨hr.2, hr.1⟩
        cases this
      exact Or.inr (Or.inr ⟨by unfold probeAnsBit; rw [hm_eq], by rw [hcm, s1_cm]; exact hnodef,
        by rw [hm_eq]; exact s1_st, by rw [hm_eq]; exact s1_reo,
        by rw [hm_eq]; exact s1_tw, by rw [hm_eq]; exact s1_id0,
        by rw [hm_eq]; exact s1_ack, by rw [waiting]; exact Nat.zero_le _,
        (fun _ => ⟨waiting, hret1⟩), (fun hc => by cases hc)⟩)
    | true =>
      simp only [↓reduceIte] at hself2
      have hr_cfg : (RttProofs.config ready.incarnation.rtt_config).Valid ∧
          (RttProofs.tcp ready.incarnation.rtt).Bounded ∧
          1000 ≤ ready.incarnation.rtt_config.minimum.val := by
        rw [hm_eq]; exact ⟨s1_rcfg ▸ hcfg, s1_rtt ▸ hbnd, s1_rcfg ▸ hmin⟩
      have hr_cap (cap : Nat)
          (configured : (RttProofs.config ready.rtt_config).maximum = some cap) :
          ready.rtt.rto.val ≤ cap := by
        change (RttProofs.config ready.incarnation.rtt_config).maximum = some cap at configured
        change ready.incarnation.rtt.rto.val ≤ cap
        rw [hm_eq] at configured ⊢
        change (RttProofs.config self1.incarnation.rtt_config).maximum = some cap at configured
        change self1.incarnation.rtt.rto.val ≤ cap
        rw [s1_rcfg] at configured
        rw [s1_rtt]
        exact hcap cap configured
      have hr_covered : UserTimeoutCovered ready now := by
        rw [hm_eq]
        exact (UserTimeoutCovered.of_cached s1Iss s1_cached).released
          ((TcpLayerTier1.reached_iff _ now true hb2).1 rfl) _ _ hcm
      rcases retransmit_timeout_burst iR iM eR eM now ready self2
          hr_cfg.1 hr_cfg.2.1 hr_cfg.2.2 hr_cap (by rw [hm_eq]; exact s1_ordered) hr_covered (by rw [hcm, s1_cm]; exact hnodef)
          ((TcpLayerTier1.reached_iff _ now true readyDue).1 rfl) hself2 with
        hlt | ⟨hle, ⟨_, hcm0, hcl0, htim0⟩ | ⟨hsr, hlsn, hcm0, htim0⟩⟩ |
          ⟨rp, rcm, rst, rreo, rtw, rid, rack, rret0⟩
      · have hp : probeAnsBit ready = probeAnsBit self1 := by unfold probeAnsBit; rw [hm_eq]
        exact Or.inl (hp ▸ hlt)
      · have hp : probeAnsBit ready = probeAnsBit self1 := by unfold probeAnsBit; rw [hm_eq]
        exact Or.inr (Or.inl ⟨hp ▸ hle, Or.inl ⟨hcm0, hcl0, htim0, hret1⟩⟩)
      · have hp : probeAnsBit ready = probeAnsBit self1 := by unfold probeAnsBit; rw [hm_eq]
        have hrs : ready.incarnation.state = self1.incarnation.state := by rw [hm_eq]
        exact Or.inr (Or.inl ⟨hp ▸ hle,
          Or.inr ⟨s1_st.symm.trans (hrs.symm.trans hsr), hlsn, hcm0, htim0, hret1⟩⟩)
      · have hp : probeAnsBit ready = probeAnsBit self1 := by unfold probeAnsBit; rw [hm_eq]
        have hrs : ready.incarnation.state = self1.incarnation.state := by rw [hm_eq]
        have hrr : ready.reopen = self1.reopen ∧
            ready.incarnation.tw_at_far = self1.incarnation.tw_at_far := by rw [hm_eq]; exact ⟨rfl, rfl⟩
        have hrtw : ready.incarnation.timers.time_wait = self1.incarnation.timers.time_wait := by
          rw [hm_eq]
        have hrid : ready.incarnation.timers.idle = self1.incarnation.timers.idle := by rw [hm_eq]
        have hrack : ready.incarnation.timers.ack = self1.incarnation.timers.ack := by rw [hm_eq]
        exact Or.inr (Or.inr ⟨rp.trans hp, by rw [rcm, hcm, s1_cm]; exact hnodef,
          rst.trans (hrs.trans s1_st),
          ⟨rreo.1.trans (hrr.1.trans s1_reo.1), rreo.2.trans (hrr.2.trans s1_reo.2)⟩,
          rtw.trans (hrtw.trans s1_tw), Nat.eq_zero_of_le_zero (by have bound := rid; rw [hrid, s1_id0] at bound; exact bound),
          le_trans rack (by rw [hrack]; exact s1_ack),
          by rw [rret0]; exact Nat.zero_le _, (fun _ => ⟨rret0, hret1⟩), (fun hc => by cases hc)⟩)

end TcpLayerTopTimersBurstRows
