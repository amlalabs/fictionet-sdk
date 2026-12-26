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
import TcpLayer.Lemmas.Timers.Burst.Rows.TickRetransmitBurst
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Effect.Conn.TimeWaitDue
import TcpLayer.Effect.Output.Tick

/-! # `output.Conn.tick` does not raise a row's burst measure

`tick_body_burst_le`: the body of `tick` (the TIME-WAIT check, `idle_due`, the
retransmission timeout, the ACK and persist timers) leaves the row's burst measure
no higher. `tick_body_unmarked`: it sets no deferral mark, unless it answers a
probe the row owed. The steps it reads are in `IdleDueBurst`, `TickRetransmitBurst`,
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

/-- A tick after which the row keeps its state, no timer counts more, and one
that counted no longer does counts less. -/
private theorem ticked_lt {B E : Type} {now : U64} {row after : conn.Conn B E} {owed : Bool} {t : conn.Timers}
    (clear : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (clear' : (after.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (state : after.incarnation.state = row.incarnation.state)
    (far : after.incarnation.tw_at_far = row.incarnation.tw_at_far)
    (time_wait : t.time_wait = row.incarnation.timers.time_wait)
    (idle : timerReached t.idle now = 0)
    (retransmit : timerReached t.retransmit now ≤ timerReached row.incarnation.timers.retransmit now)
    (ack : timerReached t.ack now ≤ timerReached row.incarnation.timers.ack now)
    (send : (timerReached t.retransmit now = 0 ∧ timerReached row.incarnation.timers.retransmit now = 1) ∨
      after.incarnation.send = row.incarnation.send)
    (paid : timerReached row.incarnation.timers.idle now = 1 ∨
      (timerReached t.retransmit now = 0 ∧ timerReached row.incarnation.timers.retransmit now = 1) ∨
      (timerReached t.ack now = 0 ∧ timerReached row.incarnation.timers.ack now = 1)) :
    tickingCount now { after with incarnation.ack_owed := owed, incarnation.timers := t } < tickingCount now row := by
  obtain ⟨rest, before, counted⟩ := tickingCount_parts now (row := row)
    (row' := { after with incarnation.ack_owed := owed, incarnation.timers := t }) clear clear' state far time_wait
  have live : liveCount (timerReached t.retransmit now) 1
      { after with incarnation.ack_owed := owed, incarnation.timers := t } ≤
      liveCount (timerReached row.incarnation.timers.retransmit now) 1 row := by
    rcases send with ⟨gone, due⟩ | same
    · have paid : 0 + liveCount 0 1 { after with incarnation.ack_owed := owed, incarnation.timers := t } + 1 ≤
          0 + 1 + liveCount 1 1 row := liveCount_timeout state (le_refl _) (Nat.zero_le _)
      rw [gone, due]
      omega
    · refine liveCount_mono state ?_ retransmit (le_refl _)
      change _ → after.incarnation.send.una.val < after.incarnation.send.next.val
      rw [same]; exact id
  change _ = rest + timerReached t.idle now + timerReached t.retransmit now + timerReached t.ack now +
    liveCount (timerReached t.retransmit now) 1 _ at counted
  rw [before, counted]
  clear before counted
  revert live
  generalize liveCount _ 1 { after with incarnation.ack_owed := owed, incarnation.timers := t } = left
  generalize liveCount _ 1 row = held
  intro live
  omega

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
    (ordered : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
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
        have := liveCount_pos (timerReached row.incarnation.timers.retransmit now) 1 (row := row)
          (by rw [hst]; exact conn.State.noConfusion)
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
        have := liveCount_pos (timerReached row.incarnation.timers.retransmit now) 1 hne'
        omega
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
    have hself2_props := tick_retransmit_burst iR iM eR eM now row self1 self2 hnodef hka_le hidle hcfg hbnd
      hmin hcap ordered hidle_due hb2 hret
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
        rw [this]
        exact (Nat.zero_add _).trans (liveCount_closed _ _ rfl)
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
        rw [this]
        exact (Nat.zero_add _).trans (liveCount_else _ _ nofun nofun)
      have hge2 : 2 ≤ tickingCount now row := by
        have live := liveCount_syn (timerReached row.incarnation.timers.retransmit now) 1 hsr
        unfold tickingCount; simp only [hnodef, ne_eq, not_true_eq_false, ↓reduceIte]; omega
      exact Or.inr ⟨hcm2, Or.inr ⟨heq, Or.inl (htc_out.symm ▸ Nat.lt_of_succ_le hge2)⟩⟩
    · by_cases hany : timerReached row.incarnation.timers.idle now = 1 ∨ b2 = true ∨ b3 = true
      · have hlt_tc : tickingCount now { self2 with incarnation.ack_owed := b4, incarnation.timers := t } <
            tickingCount now row := by
          refine ticked_lt hnodef hcm2 hst2_eq hreo2.2 (ht_f.1.trans htw2) (by rw [ht_f.2.1]; exact hid2)
            (by rw [ht_f.2.2.1]; exact hret2_le) (by rw [ht_f.2.2.2]; exact hi1_le.1.trans hack2) ?_ ?_
          · cases hb : b2 with
            | true => rw [ht_f.2.2.1]; exact Or.inl (hret2_t hb)
            | false =>
              have kept := idle_due_send hidle_due
              exact Or.inr ((congrArg (fun c => c.incarnation.send) (hret2_f hb)).trans kept)
          · rw [ht_f.2.2.1, ht_f.2.2.2]
            refine hany.imp id (Or.imp hret2_t fun hb => ?_)
            obtain ⟨gone, due⟩ := hi1_le.2.1 hb
            exact ⟨gone, Nat.le_antisymm (timerReached_le _ _) (due.symm.trans_le hack2)⟩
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
        · have same : self2 = { row with owes := true, now := TcpEffect.tickClock row now } := hs2_r.trans hs1_r
          refine tickingCount_congr now ?_ hst2_eq hreo2.2 (ht_f.1.trans htw2) (ht_f.2.1.trans ?_)
            (ht_f.2.2.1.trans ?_) (ht_f.2.2.2.trans (hi1_eq.trans ?_)) ?_ ?_ <;> simp only [same]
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
    (ordered : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (h : TcpEffect.TickRun iR iM eR eM row now row') :
    rowBurstLe now row row' :=
  (tick_body_unmarked iR iM eR eM now row row' hnodef hka_le hidle hcfg hbnd hmin hcap
    ordered h).elim
    Or.inl And.right

end TcpLayerTopTimersBurstRows
