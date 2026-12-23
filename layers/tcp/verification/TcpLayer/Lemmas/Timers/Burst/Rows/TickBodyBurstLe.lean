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

/-! # `output.Conn.tick` does not raise a row's burst measure

`tick_body_burst_le`: the body of `tick` (the TIME-WAIT check, `idle_due`, the
retransmission timeout, the ACK and persist timers) leaves the row's burst measure
no higher. `tick_body_unmarked`: it sets no deferral mark, unless it answers a
probe the row owed. The steps it reads are in `IdleDueBurst`, `RetransmitTimeoutBurst`,
`ArmIdleWithFar` and `CloseRowTicking`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false
open TcpLayerTopTimersBurstSent (sat_add_val timerReached_of_not timerReached_far timerReached_sat_add_pos)

namespace TcpLayerTopTimersBurstRows

/-- A tick of a row with no deferral mark answers a probe it owed, or sets no
mark and does not raise the row's burst. -/
theorem tick_body_unmarked {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row row' : conn.Conn B E)
    (hnodef : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hka_le : row.incarnation.keep_alive_from.val ≤ now.val)
    (hidle : IdleDeadlineOk row)
    (hcfg : (RttProofs.config row.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp row.incarnation.rtt).Bounded)
    (hmin : 1000 ≤ row.incarnation.rtt_config.minimum.val)
    (hcap : ∀ cap, (RttProofs.config row.rtt_config).maximum = some cap → row.rtt.rto.val ≤ cap)
    (h : TcpEffect.TickRun iR iM eR eM row now row') :
    probeAnsBit row' < probeAnsBit row ∨
      ((row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧ rowBurstLe now row row') := by
  have mk_tw_iff {tw_due : Bool}
      (htw : conn.Conn.time_wait_due iR iM eR eM (TcpEffect.tickClocked row now) now = ok tw_due) :
      tw_due = true ↔ row.incarnation.state = .TimeWait ∧
        ((row.incarnation.timers.time_wait.val ≤ now.val ∧ row.incarnation.timers.time_wait.val < seq.FAR.val) ∨
         (now = seq.FAR ∧ row.incarnation.tw_at_far = true)) := by
    rewrite [conn.Conn.time_wait_due_eq] at htw
    cases hst : row.incarnation.state <;> simp only [hst, bind_ok, Bool.false_eq_true, ↓reduceIte] at htw
    all_goals try (obtain rfl := ok_inj htw; simp [hst])
    obtain ⟨b1, hb1, htw⟩ := bind_ok_inv htw
    have hb1_iff := TcpLayerTier1.reached_iff row.incarnation.timers.time_wait now b1 hb1
    cases b1 with
    | true =>
      simp only [↓reduceIte] at htw; obtain rfl := ok_inj htw
      simp [hb1_iff.1 rfl]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at htw; obtain rfl := ok_inj htw
      have hnb : ¬ (row.incarnation.timers.time_wait.val ≤ now.val ∧ row.incarnation.timers.time_wait.val < seq.FAR.val) :=
        fun h1 => by have := hb1_iff.2 h1; cases this
      simp [hnb]
  match h with
  | .quiet .. => exact Or.inr ⟨hnodef, rowBurstLe_refl now row⟩
  | .time_wait_close (tw_due_ok := htw) (close_ok := h) .. =>
    have htw_iff := mk_tw_iff htw
    obtain ⟨c1, c2, _, clear, _, _⟩ := close_row_ticking_zero iR iM eR eM now _ row' h
    have c1' : probeAnsBit row' ≤ probeAnsBit row := c1
    by_cases hlt : probeAnsBit row' < probeAnsBit row
    · exact Or.inl hlt
    have heq : probeAnsBit row' = probeAnsBit row := by omega
    have hpos : 0 < tickingCount now row := by
      obtain ⟨hst, htw | ⟨hfar, htwf⟩⟩ := htw_iff.1 rfl
      · unfold tickingCount; simp only [hnodef, ne_eq, not_true_eq_false, ↓reduceIte]
        have : timerReached row.incarnation.timers.time_wait now = 1 := by unfold timerReached; simp [htw.1, htw.2]
        omega
      · unfold tickingCount; simp only [hnodef, ne_eq, not_true_eq_false, hst, ↓reduceIte]
        omega
    exact Or.inr ⟨clear, Or.inr ⟨heq, Or.inl (by omega)⟩⟩
  | .fin_wait_2_deleted (delete_ok := deleted) .. =>
    obtain ⟨send, early, sacked, _, _, _, close⟩ :=
      (TcpEffect.flush_and_close_effect iR iM eR eM _ _).mp deleted
    obtain ⟨_, _, _, clear, _, _⟩ := close_row_ticking_zero iR iM eR eM now _ row' close
    exact Or.inr ⟨clear, close_row_burst_le iR iM eR eM now
      (TcpEffect.discardedRow (TcpEffect.tickOwedRow row now) send early sacked) row' close⟩
  | .idle_closed (self1 := self1) (idle_due_ok := hidle_due) .. =>
    obtain ⟨id_p, id_cl, id_nc⟩ := idle_due_burst iR iM eR eM now (TcpEffect.tickOwedRow row now)
      self1 true hka_le hidle hidle_due
    have id_p' : probeAnsBit self1 ≤ probeAnsBit row := id_p
    obtain ⟨hc0, hdisj, clear⟩ := id_cl rfl
    by_cases hlt : probeAnsBit self1 < probeAnsBit row
    · exact Or.inl hlt
    have heq : probeAnsBit self1 = probeAnsBit row := by omega
    have hpos : 0 < tickingCount now row := by
      unfold tickingCount; simp only [hnodef, ne_eq, not_true_eq_false, ↓reduceIte]
      rcases hdisj with ht1 | hne
      · have : timerReached row.incarnation.timers.idle now = 1 := ht1; omega
      · have hne' : row.incarnation.state ≠ conn.State.Closed := hne
        cases hs : row.incarnation.state with
        | Closed => exact absurd hs hne'
        | _ => dsimp only; omega
    exact Or.inr ⟨clear, Or.inr ⟨heq, Or.inl (by omega)⟩⟩
  | .timers (self1 := self1) (self2 := self2) (idle_due_ok := hidle_due) (retrans_run := hret)
      (tail_run := htail) .. =>
    obtain ⟨id_p, id_cl, id_nc⟩ := idle_due_burst iR iM eR eM now (TcpEffect.tickOwedRow row now)
      self1 false hka_le hidle hidle_due
    have id_p' : probeAnsBit self1 ≤ probeAnsBit row := id_p
    obtain ⟨id_peq, s1_rtt, s1_rcfg, s1_cm, s1_st, s1_reo, s1_tw, s1_ret, s1_ack, s1_id0, s1_eq, s1_cached⟩ := id_nc rfl
    have id_peq' : probeAnsBit self1 = probeAnsBit row := id_peq
    obtain ⟨b2, hb2⟩ : ∃ b2, seq.reached self1.incarnation.timers.retransmit now = ok b2 := by
      match hret with
      | .not_due h0 => exact ⟨_, h0⟩
      | .timeout h0 _ _ => exact ⟨_, h0⟩
      | .ecn_hold_none h0 _ _ _ _ => exact ⟨_, h0⟩
      | .ecn_hold_deferred_wait h0 _ _ _ _ _ => exact ⟨_, h0⟩
      | .ecn_hold_deferred_due h0 _ _ _ _ _ _ _ => exact ⟨_, h0⟩
    obtain @⟨b3, _, _, t, hb3, _, _, ht⟩ := htail
    dsimp only [TcpEffect.tickTailRow]
    have hb4 : (if b3 then ok (true, seq.FAR)
        else ok (self2.incarnation.ack_owed, self2.incarnation.timers.ack) : Result (Bool × U64)) =
        ok (TcpEffect.tickAckOwed self2 b3, TcpEffect.tickAckTimer self2 b3) := by
      cases b3 <;> rfl
    generalize TcpEffect.tickAckOwed self2 b3 = b4 at hb4 ⊢
    generalize TcpEffect.tickAckTimer self2 b3 = i1 at hb4 ht ⊢
    have ht_f : t.time_wait = self2.incarnation.timers.time_wait ∧ t.idle = self2.incarnation.timers.idle ∧
        t.retransmit = self2.incarnation.timers.retransmit ∧ t.ack = i1 := by
      rw [TcpEffect.settle_eq] at ht
      obtain rfl := ok_inj ht
      exact ⟨rfl, rfl, rfl, rfl⟩
    have hi1_le : timerReached i1 now ≤ timerReached self2.incarnation.timers.ack now ∧
        (b3 = true → timerReached i1 now = 0 ∧ timerReached self2.incarnation.timers.ack now = 1) ∧
        (b3 = false → i1 = self2.incarnation.timers.ack ∧ b4 = self2.incarnation.ack_owed) := by
      cases b3 with
      | true =>
        simp only [↓reduceIte] at hb4
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hb4)
        have hr := (TcpLayerTier1.reached_iff self2.incarnation.timers.ack now true hb3).1 rfl
        have ht1 : timerReached self2.incarnation.timers.ack now = 1 := by unfold timerReached; simp [hr.1, hr.2]
        exact ⟨by rw [timerReached_far]; exact Nat.zero_le _,
          fun _ => ⟨timerReached_far now, ht1⟩, fun hc => by cases hc⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hb4
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hb4)
        exact ⟨le_refl _, (fun hc => by cases hc), (fun _ => ⟨rfl, rfl⟩)⟩
    -- Analyze `b2` (retransmit) and `timerReached row.incarnation.timers.idle now`
    have hself2_props :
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
            hs1_cfg.1 hs1_cfg.2.1 hs1_cfg.2.2 hs1_cap s1_cached hself2 with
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
          have hr_cached : ready.timers.idle.val ≤ min (kaDeadline ready) (utDeadline ready) := by
            have hmx : self1.incarnation.send.max = self1.incarnation.send.una := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at held; exact held.1
            have hnlt : ¬ self1.incarnation.send.una.val < self1.incarnation.send.max.val := by
              rw [hmx]; exact Nat.lt_irrefl _
            rw [hm_eq]
            unfold utDeadline at s1_cached ⊢
            simp only [hnlt, ↓reduceIte] at s1_cached ⊢
            exact s1_cached
          rcases retransmit_timeout_burst iR iM eR eM now ready self2
              hr_cfg.1 hr_cfg.2.1 hr_cfg.2.2 hr_cap hr_cached hself2 with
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
    -- Combine `self2` and `ack` (`b3`)
    rcases hself2_props with hpa_lt | ⟨hpa_le, hcl2 | hlsn2⟩ |
        ⟨hp2, hcm2, hst2_eq, hreo2, htw2, hid2, hack2, hret2_le, hret2_t, hret2_f⟩
    · exact Or.inl (by change probeAnsBit self2 < probeAnsBit row; rw [← id_peq']; exact hpa_lt)
    · obtain ⟨hcm2, hst2_cl, htim2, hret1⟩ := hcl2
      have hpa_le' : probeAnsBit self2 ≤ probeAnsBit row := le_trans hpa_le (le_of_eq id_peq')
      by_cases hlt : probeAnsBit self2 < probeAnsBit row
      · exact Or.inl hlt
      have heq : probeAnsBit { self2 with incarnation.ack_owed := b4, incarnation.timers := t } = probeAnsBit row := by
        change probeAnsBit self2 = probeAnsBit row; omega
      have htc_out : tickingCount now { self2 with incarnation.ack_owed := b4, incarnation.timers := t } = 0 := by
        unfold tickingCount
        simp only [hcm2, ne_eq, not_true_eq_false, ↓reduceIte, hst2_cl,
          ht_f.1, ht_f.2.1, ht_f.2.2.1, ht_f.2.2.2, htim2, conn.Timers.NONE_eq, timerReached_far]
        have : timerReached i1 now = 0 := by
          have := hi1_le.1; rw [htim2, conn.Timers.NONE_eq, timerReached_far] at this; omega
        simp [this]
      have hpos : 0 < tickingCount now row := by
        unfold tickingCount; simp only [hnodef, ne_eq, not_true_eq_false, ↓reduceIte]; omega
      exact Or.inr ⟨hcm2, Or.inr ⟨heq, Or.inl (htc_out.symm ▸ hpos)⟩⟩
    · obtain ⟨hsr, hlsn, hcm2, htim2, hret1⟩ := hlsn2
      have hpa_le' : probeAnsBit self2 ≤ probeAnsBit row := le_trans hpa_le (le_of_eq id_peq')
      by_cases hlt : probeAnsBit self2 < probeAnsBit row
      · exact Or.inl hlt
      have heq : probeAnsBit { self2 with incarnation.ack_owed := b4, incarnation.timers := t } = probeAnsBit row := by
        change probeAnsBit self2 = probeAnsBit row; omega
      have htc_out : tickingCount now { self2 with incarnation.ack_owed := b4, incarnation.timers := t } = 1 := by
        unfold tickingCount
        simp only [hcm2, ne_eq, not_true_eq_false, ↓reduceIte, hlsn,
          ht_f.1, ht_f.2.1, ht_f.2.2.1, ht_f.2.2.2, htim2, conn.Timers.NONE_eq, timerReached_far]
        have : timerReached i1 now = 0 := by
          have := hi1_le.1; rw [htim2, conn.Timers.NONE_eq, timerReached_far] at this; omega
        simp [this]
      have hge2 : 2 ≤ tickingCount now row := by
        unfold tickingCount; simp only [hnodef, ne_eq, not_true_eq_false, hsr, ↓reduceIte]; omega
      exact Or.inr ⟨hcm2, Or.inr ⟨heq, Or.inl (htc_out.symm ▸ Nat.lt_of_succ_le hge2)⟩⟩
    · by_cases hany : timerReached row.incarnation.timers.idle now = 1 ∨ b2 = true ∨ b3 = true
      · have hlt_tc : tickingCount now { self2 with incarnation.ack_owed := b4, incarnation.timers := t } <
            tickingCount now row := by
          unfold tickingCount
          simp only [hnodef, hcm2, ne_eq, not_true_eq_false, ↓reduceIte,
            hst2_eq, hreo2.2, ht_f.1, ht_f.2.1, ht_f.2.2.1, ht_f.2.2.2, htw2, hid2]
          have ha_le : timerReached i1 now ≤ timerReached row.incarnation.timers.ack now :=
            le_trans hi1_le.1 hack2
          rcases hany with hid1 | hb2t | hb3t
          · omega
          · obtain ⟨hr0, hr1⟩ := hret2_t hb2t; omega
          · obtain ⟨ha0, ha1⟩ := hi1_le.2.1 hb3t; omega
        exact Or.inr ⟨hcm2, Or.inr ⟨hp2.trans id_peq', Or.inl hlt_tc⟩⟩
      · push Not at hany
        obtain ⟨hid_ne1, hb2f, hb3f⟩ := hany
        have hid0 : timerReached row.incarnation.timers.idle now = 0 := by
          have := timerReached_le row.incarnation.timers.idle now; omega
        have hb2f' : b2 = false := by
          cases b2 with | false => rfl | true => exact absurd rfl hb2f
        have hb3f' : b3 = false := by
          cases b3 with | false => rfl | true => exact absurd rfl hb3f
        have hs1_r : self1 = { row with owes := true, now := TcpEffect.tickClock row now } := s1_eq hid0
        have hs2_r : self2 = self1 := hret2_f hb2f'
        obtain ⟨hi1_eq, hb4_eq⟩ := hi1_le.2.2 hb3f'
        refine Or.inr ⟨hcm2, Or.inr ⟨hp2.trans id_peq', Or.inr ⟨?_, Or.inr ⟨?_, ?_⟩⟩⟩⟩
        · unfold tickingCount
          simp only [hnodef, hcm2, ne_eq, not_true_eq_false, ↓reduceIte,
            hst2_eq, hreo2.2, ht_f.1, ht_f.2.1, ht_f.2.2.1, ht_f.2.2.2,
            htw2, hid2, hi1_eq, hs2_r, hs1_r, hid0]
        · unfold resetBit; rw [hs2_r, hs1_r]
        · simp only [rowSendProgress, synUnsentBit, resendRank, hb4_eq, hs2_r, hs1_r]; exact le_refl _

theorem tick_body_burst_le {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row row' : conn.Conn B E)
    (hnodef : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hka_le : row.incarnation.keep_alive_from.val ≤ now.val)
    (hidle : IdleDeadlineOk row)
    (hcfg : (RttProofs.config row.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp row.incarnation.rtt).Bounded)
    (hmin : 1000 ≤ row.incarnation.rtt_config.minimum.val)
    (hcap : ∀ cap, (RttProofs.config row.rtt_config).maximum = some cap → row.rtt.rto.val ≤ cap)
    (h : TcpEffect.TickRun iR iM eR eM row now row') :
    rowBurstLe now row row' :=
  (tick_body_unmarked iR iM eR eM now row row' hnodef hka_le hidle hcfg hbnd hmin hcap h).elim
    Or.inl And.right

end TcpLayerTopTimersBurstRows
