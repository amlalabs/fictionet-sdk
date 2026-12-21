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
import TcpLayer.Lemmas.Timers.Burst.Rows.IdleDueBurst
import TcpLayer.Lemmas.Timers.Burst.Rows.RetransmitTimeoutBurst
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Conn.TimersNone

/-! # `output.Conn.tick` does not raise a row's burst measure

`tick_body_burst_le`: the body of `tick` (the TIME-WAIT check, `idle_due`, the
retransmission timeout, the ACK and persist timers) leaves the row's burst measure
no higher. The steps it reads are in `IdleDueBurst`, `RetransmitTimeoutBurst`,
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

theorem tick_body_burst_le {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now i_now : U64) (row row' : conn.Conn B E) (tw_due : Bool)
    (hnodef : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hka_le : row.incarnation.keep_alive_from.val ≤ now.val)
    (hidle : IdleDeadlineOk row)
    (hcfg : (RttProofs.config row.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp row.incarnation.rtt).Bounded)
    (hmin : 1000 ≤ row.incarnation.rtt_config.minimum.val)
    (hcap : ∀ cap, (RttProofs.config row.rtt_config).maximum = some cap → row.rtt.rto.val ≤ cap)
    (htw_iff : tw_due = true ↔ row.incarnation.state = .TimeWait ∧
      ((row.incarnation.timers.time_wait.val ≤ now.val ∧ row.incarnation.timers.time_wait.val < seq.FAR.val) ∨
       (now = seq.FAR ∧ row.incarnation.tw_at_far = true)))
    (h : (if tw_due then
            arrive.Conn.close_row iR iM eR eM
              { row with owes := true, now := i_now, reports := { row.reports with close := conn.CloseReport.Normal, pending := true } }
          else do
            let (b1, self1) ← alive.Conn.idle_due iR iM eR eM { row with owes := true, now := i_now } now
            if b1 then ok self1
            else do
              let b2 ← seq.reached self1.incarnation.timers.retransmit now
              let self2 ← if b2 then
                  if (decide (self1.incarnation.send.max = self1.incarnation.send.una) &&
                      self1.incarnation.ecn.timer_hold) = true then do
                    let (fh, pending) ← match self1.incarnation.retrans.first_handoff with
                      | conn.FirstHandoff.None => ok (conn.FirstHandoff.None, false)
                      | conn.FirstHandoff.Deferred => ok (conn.FirstHandoff.Deferred, true)
                    let deadline ← if pending then do
                        let rto ← conn.Conn.rto_ms iR iM eR eM
                          { self1 with
                                       incarnation.retrans.first_handoff := fh,
                                       incarnation.ecn.timer_hold := false }
                        ok (core.num.U64.saturating_add self1.incarnation.retrans.retry_since rto)
                      else ok seq.FAR
                    let due ← seq.reached deadline now
                    let reduced ← if (decide (¬ pending = true) || due) = true
                      then self1.incarnation.send.data_end else ok self1.incarnation.ecn.reduced_until
                    let ready ← conn.Conn.refresh_cold_mask iR iM eR eM
                      { self1 with
                                   incarnation.timers.retransmit := deadline,
                                   incarnation.retrans.first_handoff := fh,
                                   incarnation.ecn := { self1.incarnation.ecn with reduced_until := reduced, timer_hold := false } }
                    if due then output.Conn.retransmit_timeout iR iM eR eM ready now else ok ready
                  else output.Conn.retransmit_timeout iR iM eR eM self1 now
                else ok self1
              let b3 ← seq.reached self2.incarnation.timers.ack now
              let (b4, i1) ← if b3 then ok (true, seq.FAR) else ok (self2.incarnation.ack_owed, self2.incarnation.timers.ack)
              let b5 ← seq.reached self2.incarnation.timers.persist now
              let b8 ← output.Conn.waits iR iM eR eM { self2 with incarnation.ack_owed := b4, incarnation.timers := { self2.incarnation.timers with ack := i1 } }
              let (s, b6) ← match self2.incarnation.state with
                | conn.State.Closed => ok (conn.State.Closed, false)
                | conn.State.Listen => ok (conn.State.Listen, false)
                | conn.State.SynSent => ok (conn.State.SynSent, true)
                | conn.State.SynReceived => ok (conn.State.SynReceived, true)
                | conn.State.Established => ok (conn.State.Established, false)
                | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
                | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
                | conn.State.CloseWait => ok (conn.State.CloseWait, false)
                | conn.State.Closing => ok (conn.State.Closing, false)
                | conn.State.LastAck => ok (conn.State.LastAck, false)
                | conn.State.TimeWait => ok (conn.State.TimeWait, false)
              let i3 ← if b5 && (((¬ b8) || (self2.incarnation.send.max != self2.incarnation.send.una)) || b6)
                then ok seq.FAR else ok self2.incarnation.timers.persist
              let t ← conn.Timers.settle { self2.incarnation.timers with persist := i3, ack := i1 }
              ok { self2 with incarnation.state := s, incarnation.ack_owed := b4, incarnation.timers := t }) = ok row') :
    rowBurstLe now row row' := by
  cases tw_due with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨c1, c2, _, _, _, _⟩ := close_row_ticking_zero iR iM eR eM now _ row' h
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
    exact Or.inr ⟨heq, Or.inl (by omega)⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨b1, self1⟩, hidle_due, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨id_p, id_cl, id_nc⟩ := idle_due_burst iR iM eR eM now { row with owes := true, now := i_now }
      self1 b1 hka_le hidle hidle_due
    have id_p' : probeAnsBit self1 ≤ probeAnsBit row := id_p
    cases b1 with
    | true =>
      simp only [↓reduceIte] at h
      obtain rfl := ok_inj h
      obtain ⟨hc0, hdisj, _⟩ := id_cl rfl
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
      exact Or.inr ⟨heq, Or.inl (by omega)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨id_peq, s1_rtt, s1_rcfg, s1_cm, s1_st, s1_reo, s1_tw, s1_ret, s1_ack, s1_id0, s1_eq, s1_cached⟩ := id_nc rfl
      have id_peq' : probeAnsBit self1 = probeAnsBit row := id_peq
      obtain ⟨b2, hb2, h⟩ := bind_ok_inv h
      obtain ⟨self2, hself2, h⟩ := bind_ok_inv h
      obtain ⟨b3, hb3, h⟩ := bind_ok_inv h
      obtain ⟨⟨b4, i1⟩, hb4, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      obtain ⟨b5, _, h⟩ := bind_ok_inv h
      obtain ⟨i2, _, h⟩ := bind_ok_inv h
      have hst2 : ∃ s b6, (match self2.incarnation.state with
          | .Closed => ok (conn.State.Closed, false)
          | .Listen => ok (conn.State.Listen, false)
          | .SynSent => ok (conn.State.SynSent, true)
          | .SynReceived => ok (conn.State.SynReceived, true)
          | .Established => ok (conn.State.Established, false)
          | .FinWait1 => ok (conn.State.FinWait1, false)
          | .FinWait2 => ok (conn.State.FinWait2, false)
          | .CloseWait => ok (conn.State.CloseWait, false)
          | .Closing => ok (conn.State.Closing, false)
          | .LastAck => ok (conn.State.LastAck, false)
          | .TimeWait => ok (conn.State.TimeWait, false)) = ok (s, b6) ∧ s = self2.incarnation.state := by
        cases self2.incarnation.state <;> exact ⟨_, _, rfl, rfl⟩
      obtain ⟨s, b6, hss2, hs2_eq⟩ := hst2
      rw [hss2, bind_ok] at h; simp only [uncurry_apply_pair] at h
      obtain ⟨i3, _, h⟩ := bind_ok_inv h
      obtain ⟨t, ht, h⟩ := bind_ok_inv h
      obtain rfl := ok_inj h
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
        cases b2 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hself2
          obtain rfl := ok_inj hself2
          exact Or.inr (Or.inr ⟨rfl, by rw [s1_cm]; exact hnodef, s1_st, s1_reo, s1_tw, s1_id0, s1_ack,
            by rw [s1_ret], (fun hc => by cases hc), (fun _ => rfl)⟩)
        | true =>
          simp only [↓reduceIte] at hself2
          have hret1 : timerReached row.incarnation.timers.retransmit now = 1 := by
            have hr := (TcpLayerTier1.reached_iff self1.incarnation.timers.retransmit now true hb2).1 rfl
            rw [s1_ret] at hr; unfold timerReached; simp [hr.1, hr.2]
          by_cases held : (decide (self1.incarnation.send.max = self1.incarnation.send.una) &&
              self1.incarnation.ecn.timer_hold) = true
          swap
          · simp only [held, ↓reduceIte] at hself2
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
            simp only [held, ↓reduceIte] at hself2
            obtain ⟨⟨fh, pending⟩, _, hself2⟩ := bind_ok_inv hself2
            simp only [uncurry_apply_pair] at hself2
            obtain ⟨deadline, _, hself2⟩ := bind_ok_inv hself2
            obtain ⟨due, hdue, hself2⟩ := bind_ok_inv hself2
            obtain ⟨reduced, _, hself2⟩ := bind_ok_inv hself2
            obtain ⟨ready, hready, hself2⟩ := bind_ok_inv hself2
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
        have heq : probeAnsBit { self2 with incarnation.state := s, incarnation.ack_owed := b4, incarnation.timers := t } = probeAnsBit row := by
          change probeAnsBit self2 = probeAnsBit row; omega
        have htc_out : tickingCount now { self2 with incarnation.state := s, incarnation.ack_owed := b4, incarnation.timers := t } = 0 := by
          unfold tickingCount
          simp only [hcm2, ne_eq, not_true_eq_false, ↓reduceIte, hs2_eq, hst2_cl,
            ht_f.1, ht_f.2.1, ht_f.2.2.1, ht_f.2.2.2, htim2, conn.Timers.NONE_eq, timerReached_far]
          have : timerReached i1 now = 0 := by
            have := hi1_le.1; rw [htim2, conn.Timers.NONE_eq, timerReached_far] at this; omega
          simp [this]
        have hpos : 0 < tickingCount now row := by
          unfold tickingCount; simp only [hnodef, ne_eq, not_true_eq_false, ↓reduceIte]; omega
        exact Or.inr ⟨heq, Or.inl (htc_out.symm ▸ hpos)⟩
      · obtain ⟨hsr, hlsn, hcm2, htim2, hret1⟩ := hlsn2
        have hpa_le' : probeAnsBit self2 ≤ probeAnsBit row := le_trans hpa_le (le_of_eq id_peq')
        by_cases hlt : probeAnsBit self2 < probeAnsBit row
        · exact Or.inl hlt
        have heq : probeAnsBit { self2 with incarnation.state := s, incarnation.ack_owed := b4, incarnation.timers := t } = probeAnsBit row := by
          change probeAnsBit self2 = probeAnsBit row; omega
        have htc_out : tickingCount now { self2 with incarnation.state := s, incarnation.ack_owed := b4, incarnation.timers := t } = 1 := by
          unfold tickingCount
          simp only [hcm2, ne_eq, not_true_eq_false, ↓reduceIte, hs2_eq, hlsn,
            ht_f.1, ht_f.2.1, ht_f.2.2.1, ht_f.2.2.2, htim2, conn.Timers.NONE_eq, timerReached_far]
          have : timerReached i1 now = 0 := by
            have := hi1_le.1; rw [htim2, conn.Timers.NONE_eq, timerReached_far] at this; omega
          simp [this]
        have hge2 : 2 ≤ tickingCount now row := by
          unfold tickingCount; simp only [hnodef, ne_eq, not_true_eq_false, hsr, ↓reduceIte]; omega
        exact Or.inr ⟨heq, Or.inl (htc_out.symm ▸ Nat.lt_of_succ_le hge2)⟩
      · by_cases hany : timerReached row.incarnation.timers.idle now = 1 ∨ b2 = true ∨ b3 = true
        · have hlt_tc : tickingCount now { self2 with incarnation.state := s, incarnation.ack_owed := b4, incarnation.timers := t } <
              tickingCount now row := by
            unfold tickingCount
            simp only [hnodef, hcm2, ne_eq, not_true_eq_false, ↓reduceIte,
              hs2_eq, hst2_eq, hreo2.2, ht_f.1, ht_f.2.1, ht_f.2.2.1, ht_f.2.2.2, htw2, hid2]
            have ha_le : timerReached i1 now ≤ timerReached row.incarnation.timers.ack now :=
              le_trans hi1_le.1 hack2
            rcases hany with hid1 | hb2t | hb3t
            · omega
            · obtain ⟨hr0, hr1⟩ := hret2_t hb2t; omega
            · obtain ⟨ha0, ha1⟩ := hi1_le.2.1 hb3t; omega
          exact Or.inr ⟨hp2.trans id_peq', Or.inl hlt_tc⟩
        · push Not at hany
          obtain ⟨hid_ne1, hb2f, hb3f⟩ := hany
          have hid0 : timerReached row.incarnation.timers.idle now = 0 := by
            have := timerReached_le row.incarnation.timers.idle now; omega
          have hb2f' : b2 = false := by
            cases b2 with | false => rfl | true => exact absurd rfl hb2f
          have hb3f' : b3 = false := by
            cases b3 with | false => rfl | true => exact absurd rfl hb3f
          have hs1_r : self1 = { row with owes := true, now := i_now } := s1_eq hid0
          have hs2_r : self2 = self1 := hret2_f hb2f'
          obtain ⟨hi1_eq, hb4_eq⟩ := hi1_le.2.2 hb3f'
          refine Or.inr ⟨hp2.trans id_peq', Or.inr ⟨?_, Or.inr ⟨?_, ?_⟩⟩⟩
          · unfold tickingCount
            simp only [hnodef, hcm2, ne_eq, not_true_eq_false, ↓reduceIte,
              hs2_eq, hst2_eq, hreo2.2, ht_f.1, ht_f.2.1, ht_f.2.2.1, ht_f.2.2.2,
              htw2, hid2, hi1_eq, hs2_r, hs1_r, hid0]
          · unfold resetBit; rw [hs2_r, hs1_r]
          · simp only [rowSendProgress, synUnsentBit, resendRank, hs2_eq, hb4_eq, hs2_r, hs1_r]; exact le_refl _

end TcpLayerTopTimersBurstRows
