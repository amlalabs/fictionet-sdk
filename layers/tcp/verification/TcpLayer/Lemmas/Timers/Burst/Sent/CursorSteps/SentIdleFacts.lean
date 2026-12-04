import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.Sent.Bits
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Fields
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows
open TcpLayerStepClock
open TcpLayerTopTimersWake (far_val)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstSent

/-! # TcpLayerTopTimersBurstSent: the sender cursor through the other steps of sent -/

/-- `Conn::resent` keeps the recovery phase and the timer resend end. -/
theorem resent_cursor_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (start text prevMax : U64)
    (h : output.Conn.resent iR iM eR eM c start text prevMax = ok c') :
    c'.incarnation.congestion.recovery = c.incarnation.congestion.recovery ∧
    c'.incarnation.send_cold.timer_resent_end = c.incarnation.send_cold.timer_resent_end ∧
    c'.incarnation.send_cold.iw_sent = c.incarnation.send_cold.iw_sent ∧
    c'.incarnation.send_cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
    c'.incarnation.send_cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
    c'.incarnation.send_cold.prev_loss_end = c.incarnation.send_cold.prev_loss_end := by
  unfold output.Conn.resent at h
  split at h
  · obtain rfl := ok_inj h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    split at h
    · obtain rfl := ok_inj h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h <;> (obtain rfl := ok_inj h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- `Conn::arm_idle` keeps the congestion state. -/
theorem arm_idle_congestion {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E)
    (h : alive.Conn.arm_idle iR iM eR eM row = ok row') :
    row'.congestion = row.incarnation.congestion := by
  unfold alive.Conn.arm_idle at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h; rfl

open Classical in
theorem utDeadline_noncl {B E : Type} (row : conn.Conn B E)
    (hums : row.settings.user_timeout_ms ≠ seq.FAR)
    (hncl : row.incarnation.state ≠ .Closed) (hnli : row.incarnation.state ≠ .Listen) (hntw : row.incarnation.state ≠ .TimeWait) :
    utDeadline row =
      if row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes ∧
         row.incarnation.send.iss.val < row.incarnation.send.una.val
      then seq.FAR.val
      else if row.incarnation.send.una.val < row.incarnation.send.max.val then
        min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val
      else if row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val then
        max (min (row.incarnation.last_heard.val + row.settings.user_timeout_ms.val) seq.FAR.val)
          (min (row.incarnation.keep_alive_from.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
      else seq.FAR.val := by
  unfold utDeadline
  rw [ite_eq_right hums]
  cases h : row.incarnation.state
  · exact absurd h hncl
  · exact absurd h hnli
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd h hntw

theorem synUnsentBit_le_sent {B E : Type} (c self6 : conn.Conn B E)
    (hisn : self6.incarnation.isn = c.incarnation.isn) (hiss : self6.incarnation.send.iss = c.incarnation.send.iss)
    (hiss_max : c.incarnation.send.iss.val ≤ c.incarnation.send.max.val)
    (hmax_ge : c.incarnation.send.max.val ≤ self6.incarnation.send.max.val)
    (hst : self6.incarnation.state = c.incarnation.state ∨
      (c.incarnation.state = .SynReceived ∧ self6.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .Established ∧ self6.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .CloseWait ∧ self6.incarnation.state = .LastAck)) :
    synUnsentBit self6 ≤ synUnsentBit c := by
  unfold synUnsentBit
  rw [hisn, hiss]
  cases c.incarnation.isn with
  | Seated => exact le_refl _
  | Due =>
    cases hst6 : self6.incarnation.state <;> try exact Nat.zero_le _
    all_goals (
      have hc_st : c.incarnation.state = self6.incarnation.state := by
        rcases hst with h | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h.symm
        all_goals (rw [h2] at hst6; cases hst6)
      rw [hc_st, hst6]
      split_ifs with h1 h2
      · exact le_refl _
      · exfalso; apply h2; apply UScalar.eq_of_val_eq
        have heq := congrArg UScalar.val h1; omega
      · exact Nat.zero_le _
      · exact le_refl _)

def SendResendFrame {B E : Type} (before after : conn.Conn B E) (plan : output.Plan) : Prop :=
  (after.incarnation.resend = before.incarnation.resend ∧ after.incarnation.send_cold.rxt = before.incarnation.send_cold.rxt ∧
    before.incarnation.ack_owed = true ∧ plan.flags = arrive.ACK ∧ plan.text = 0#u64) ∨
  ((before.incarnation.resend = .No → after.incarnation.resend = .No) ∧
    (before.incarnation.resend = .First → after.incarnation.resend = .No) ∧
    (before.incarnation.resend = .Lost → after.incarnation.resend = .No ∨
      (after.incarnation.resend = .Lost ∧ plan.text ≠ 0#u64 ∧
        (before.incarnation.send_cold.rxt.val < plan.seq.val + plan.text.val →
          after.incarnation.send_cold.rxt.val = plan.seq.val + plan.text.val) ∧
        before.incarnation.send_cold.ep_seg_sent.val + 1 < before.incarnation.send_cold.ep_seg_budget.val ∧
        plan.seq.val < before.incarnation.send.max.val)) ∧
    ((after.incarnation.send_cold.rxt = before.incarnation.send_cold.rxt ∧
        (plan.text = 0#u64 ∨ before.incarnation.send.max.val ≤ plan.seq.val ∨
          before.incarnation.resend = .No)) ∨
      (after.incarnation.send_cold.rxt.val = plan.seq.val + plan.text.val ∧
        plan.seq.val < before.incarnation.send.max.val ∧ plan.text ≠ 0#u64 ∧
        before.incarnation.resend ≠ .No)))

/-- The tail of `output.Conn.sent` (timer settle, Nagle, `owes`) changes only `owes` and the timers. -/
theorem sent_tail_shape {B E : Type}
    (self6 self7 self8 c1 : conn.Conn B E) (tc2 b_mt : Bool) (unsent_v : U64)
    (hs7 : (if tc2 then do
        let t1 ← conn.Timers.settle self6.incarnation.timers
        ok { self6 with incarnation.timers := t1 }
      else ok self6) = ok self7)
    (hs8 : (if unsent_v > 0#u64 then do
        let (n1, b8) ← match self7.settings.nagle with
          | conn.Nagle.On => ok (conn.Nagle.On, false)
          | conn.Nagle.Off => ok (conn.Nagle.Off, true)
        let b9 ← seq.reached self7.incarnation.timers.persist self7.now
        ok ({ self7 with settings.nagle := n1 }, (((unsent_v >= self7.incarnation.agreed.send_mss) || b8) || (self7.incarnation.send.next = self7.incarnation.send.una)) || b9)
      else ok (self7, false)) = ok (self8, b_mt))
    (h : (do
      let (f1, b8) ← match self8.incarnation.send.fin with
        | conn.Fin.None => ok (conn.Fin.None, true)
        | conn.Fin.Queued => ok (conn.Fin.Queued, false)
        | conn.Fin.Sent _ => ok (self8.incarnation.send.fin, false)
      let (r6, b9) ← match self8.incarnation.resend with
        | conn.Resend.No => ok (conn.Resend.No, true)
        | conn.Resend.First => ok (conn.Resend.First, false)
        | conn.Resend.Lost => ok (conn.Resend.Lost, false)
      let (ka1, b10) ← match self8.incarnation.keep_alive_owed with
        | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
        | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
      let (r7, b11) ← match self8.reset with
        | conn.Reset.None => ok (conn.Reset.None, true)
        | conn.Reset.Owed _ _ _ _ _ _ _ => ok (self8.reset, false)
      if ((((((¬ self8.incarnation.ack_owed) && (¬ b_mt)) && b8) && b9) && (¬ b10)) && b11) && (self8.incarnation.send.next != self8.incarnation.send.iss)
      then ok { self8 with owes := false, incarnation.resend := r6, incarnation.keep_alive_owed := ka1, incarnation.send := { self8.incarnation.send with fin := f1 }, reset := r7 }
      else ok { self8 with incarnation.resend := r6, incarnation.keep_alive_owed := ka1, incarnation.send := { self8.incarnation.send with fin := f1 }, reset := r7 }) = ok c1) :
    c1 = { self7 with owes := c1.owes } ∧ self7 = { self6 with incarnation.timers := self7.incarnation.timers } ∧
    self7.incarnation.timers.time_wait = self6.incarnation.timers.time_wait ∧ self7.incarnation.timers.idle = self6.incarnation.timers.idle ∧
    self7.incarnation.timers.retransmit = self6.incarnation.timers.retransmit ∧ self7.incarnation.timers.ack = self6.incarnation.timers.ack := by
  have hs7_f : self7 = { self6 with incarnation.timers := self7.incarnation.timers } ∧
      self7.incarnation.timers.time_wait = self6.incarnation.timers.time_wait ∧
      self7.incarnation.timers.idle = self6.incarnation.timers.idle ∧
      self7.incarnation.timers.retransmit = self6.incarnation.timers.retransmit ∧
      self7.incarnation.timers.ack = self6.incarnation.timers.ack := by
    split at hs7
    · obtain ⟨t1, ht1, hs7⟩ := bind_ok_inv hs7; obtain rfl := ok_inj hs7
      unfold conn.Timers.settle at ht1
      obtain ⟨_, _, ht1⟩ := bind_ok_inv ht1
      obtain ⟨_, _, ht1⟩ := bind_ok_inv ht1
      obtain ⟨_, _, ht1⟩ := bind_ok_inv ht1
      obtain ⟨_, _, ht1⟩ := bind_ok_inv ht1
      obtain rfl := ok_inj ht1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · obtain rfl := ok_inj hs7; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hs8_eq : self8 = self7 := by
    split at hs8
    · obtain ⟨⟨n1, _⟩, hn1, hs8⟩ := bind_ok_inv hs8; simp only [uncurry_apply_pair] at hs8
      have hn1_eq : n1 = self7.settings.nagle := by
        cases hn : self7.settings.nagle <;> rw [hn] at hn1 <;> exact (Prod.mk.inj (ok_inj hn1)).1.symm
      obtain ⟨_, _, hs8⟩ := bind_ok_inv hs8
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs8); rw [hn1_eq]
    · exact (Prod.mk.inj (ok_inj hs8)).1.symm
  obtain ⟨⟨f1, _⟩, hf1, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hf1_eq : f1 = self8.incarnation.send.fin := by
    cases hf : self8.incarnation.send.fin <;> rw [hf] at hf1 <;> exact (Prod.mk.inj (ok_inj hf1)).1.symm
  obtain ⟨⟨r6, _⟩, hr6, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hr6_eq : r6 = self8.incarnation.resend := by
    cases hr : self8.incarnation.resend <;> rw [hr] at hr6 <;> exact (Prod.mk.inj (ok_inj hr6)).1.symm
  obtain ⟨⟨ka1, _⟩, hka1, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hka1_eq : ka1 = self8.incarnation.keep_alive_owed := by
    cases hk : self8.incarnation.keep_alive_owed <;> rw [hk] at hka1 <;> exact (Prod.mk.inj (ok_inj hka1)).1.symm
  obtain ⟨⟨r7, _⟩, hr7, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hr7_eq : r7 = self8.reset := by
    cases hr : self8.reset <;> rw [hr] at hr7 <;> exact (Prod.mk.inj (ok_inj hr7)).1.symm
  have hc1_eq : c1 = { self7 with owes := c1.owes } := by
    split at h <;> (obtain rfl := ok_inj h; rw [hr6_eq, hka1_eq, hf1_eq, hr7_eq, hs8_eq])
  exact ⟨hc1_eq, hs7_f⟩

theorem sent_tail_burst_eq {B E : Type}
    (now : U64) (self6 self7 self8 c1 : conn.Conn B E) (tc2 b_mt : Bool) (unsent_v : U64)
    (hs7 : (if tc2 then do
        let t1 ← conn.Timers.settle self6.incarnation.timers
        ok { self6 with incarnation.timers := t1 }
      else ok self6) = ok self7)
    (hs8 : (if unsent_v > 0#u64 then do
        let (n1, b8) ← match self7.settings.nagle with
          | conn.Nagle.On => ok (conn.Nagle.On, false)
          | conn.Nagle.Off => ok (conn.Nagle.Off, true)
        let b9 ← seq.reached self7.incarnation.timers.persist self7.now
        ok ({ self7 with settings.nagle := n1 }, (((unsent_v >= self7.incarnation.agreed.send_mss) || b8) || (self7.incarnation.send.next = self7.incarnation.send.una)) || b9)
      else ok (self7, false)) = ok (self8, b_mt))
    (h : (do
      let (f1, b8) ← match self8.incarnation.send.fin with
        | conn.Fin.None => ok (conn.Fin.None, true)
        | conn.Fin.Queued => ok (conn.Fin.Queued, false)
        | conn.Fin.Sent _ => ok (self8.incarnation.send.fin, false)
      let (r6, b9) ← match self8.incarnation.resend with
        | conn.Resend.No => ok (conn.Resend.No, true)
        | conn.Resend.First => ok (conn.Resend.First, false)
        | conn.Resend.Lost => ok (conn.Resend.Lost, false)
      let (ka1, b10) ← match self8.incarnation.keep_alive_owed with
        | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
        | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
      let (r7, b11) ← match self8.reset with
        | conn.Reset.None => ok (conn.Reset.None, true)
        | conn.Reset.Owed _ _ _ _ _ _ _ => ok (self8.reset, false)
      if ((((((¬ self8.incarnation.ack_owed) && (¬ b_mt)) && b8) && b9) && (¬ b10)) && b11) && (self8.incarnation.send.next != self8.incarnation.send.iss)
      then ok { self8 with owes := false, incarnation.resend := r6, incarnation.keep_alive_owed := ka1, incarnation.send := { self8.incarnation.send with fin := f1 }, reset := r7 }
      else ok { self8 with incarnation.resend := r6, incarnation.keep_alive_owed := ka1, incarnation.send := { self8.incarnation.send with fin := f1 }, reset := r7 }) = ok c1) :
    probeAnsBit c1 = probeAnsBit self6 ∧
    tickingCount now c1 = tickingCount now self6 ∧
    resetBit c1 = resetBit self6 ∧
    rowSendProgress c1 = rowSendProgress self6 := by
  obtain ⟨hc1_eq, hs7_e, h_tw, h_id, h_re, h_ack⟩ :=
    sent_tail_shape self6 self7 self8 c1 tc2 b_mt unsent_v hs7 hs8 h
  exact burst_fields_congr now c1 self6
    (by rw [hc1_eq, hs7_e]) (by rw [hc1_eq, hs7_e]) (by rw [hc1_eq, hs7_e])
    (by rw [hc1_eq, hs7_e]) (by rw [hc1_eq, hs7_e])
    (by rw [hc1_eq, hs7_e, h_tw]) (by rw [hc1_eq, hs7_e, h_id])
    (by rw [hc1_eq, hs7_e, h_re]) (by rw [hc1_eq, hs7_e, h_ack])
    (by rw [hc1_eq, hs7_e]) (by rw [hc1_eq, hs7_e]) (by rw [hc1_eq, hs7_e])
    (by rw [hc1_eq, hs7_e]) (by rw [hc1_eq, hs7_e]) (by rw [hc1_eq, hs7_e])
    (by rw [hc1_eq, hs7_e])

theorem sent_pre6_bridge {B E : Type}
    (now pers1 : U64) (c_tup self6_cold self5 : conn.Conn B E)
    (htup_all :
      c_tup.incarnation.state = self5.incarnation.state ∧ c_tup.incarnation.ack_owed = self5.incarnation.ack_owed ∧
      c_tup.incarnation.resend = self5.incarnation.resend ∧ c_tup.incarnation.keep_alive_owed = self5.incarnation.keep_alive_owed ∧
      c_tup.incarnation.send = self5.incarnation.send ∧ c_tup.incarnation.rtt = self5.incarnation.rtt ∧ c_tup.incarnation.isn = self5.incarnation.isn ∧
      c_tup.incarnation.probes_unanswered = self5.incarnation.probes_unanswered ∧
      (c_tup.incarnation.probe_answered = self5.incarnation.probe_answered ∨
        (self5.incarnation.probe_answered = conn.Answered.Yes ∧ c_tup.incarnation.probe_answered = conn.Answered.No)) ∧
      c_tup.reset = self5.reset ∧ c_tup.settings.keep_alive_ms = self5.settings.keep_alive_ms ∧
      c_tup.settings.user_timeout_ms = self5.settings.user_timeout_ms ∧ c_tup.incarnation.last_heard = self5.incarnation.last_heard ∧
      c_tup.incarnation.keep_alive_from = self5.incarnation.keep_alive_from ∧ c_tup.incarnation.outstanding_since = self5.incarnation.outstanding_since ∧
      c_tup.reopen = self5.reopen ∧ c_tup.incarnation.send_cold.rxt = self5.incarnation.send_cold.rxt ∧
      (c_tup.incarnation.timers.time_wait = self5.incarnation.timers.time_wait ∧
        c_tup.incarnation.tw_at_far = self5.incarnation.tw_at_far) ∧ c_tup.incarnation.timers.ack = self5.incarnation.timers.ack ∧
      c_tup.incarnation.timers.idle = self5.incarnation.timers.idle ∧
      (c_tup.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (self5.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      timerReached c_tup.incarnation.timers.retransmit now ≤ timerReached self5.incarnation.timers.retransmit now ∧
      c_tup.incarnation.last_keep_alive = self5.incarnation.last_keep_alive)
    (hs6_cold_f :
      self6_cold = { c_tup with
        incarnation.cold_mask := self6_cold.incarnation.cold_mask,
        incarnation.probe_answered := self6_cold.incarnation.probe_answered, incarnation.retrans := self6_cold.incarnation.retrans,
        incarnation.ecn := self6_cold.incarnation.ecn, incarnation.send_cold := self6_cold.incarnation.send_cold } ∧
      self6_cold.incarnation.send_cold.rxt = c_tup.incarnation.send_cold.rxt ∧
      (self6_cold.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c_tup.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (self6_cold.incarnation.probe_answered = c_tup.incarnation.probe_answered ∨
        (c_tup.incarnation.probe_answered = conn.Answered.Yes ∧ self6_cold.incarnation.probe_answered = conn.Answered.No))) :
    let c_pre6 : conn.Conn B E := { self6_cold with incarnation.timers := { self6_cold.incarnation.timers with persist := pers1 } }
    c_pre6.incarnation.state = self5.incarnation.state ∧ c_pre6.incarnation.ack_owed = self5.incarnation.ack_owed ∧
    c_pre6.incarnation.resend = self5.incarnation.resend ∧ c_pre6.incarnation.keep_alive_owed = self5.incarnation.keep_alive_owed ∧
    c_pre6.incarnation.send = self5.incarnation.send ∧ c_pre6.incarnation.rtt = self5.incarnation.rtt ∧ c_pre6.incarnation.isn = self5.incarnation.isn ∧
    c_pre6.incarnation.probes_unanswered = self5.incarnation.probes_unanswered ∧
    (c_pre6.incarnation.probe_answered = self5.incarnation.probe_answered ∨
      (self5.incarnation.probe_answered = conn.Answered.Yes ∧ c_pre6.incarnation.probe_answered = conn.Answered.No)) ∧
    c_pre6.reset = self5.reset ∧ c_pre6.settings.keep_alive_ms = self5.settings.keep_alive_ms ∧
    c_pre6.settings.user_timeout_ms = self5.settings.user_timeout_ms ∧ c_pre6.incarnation.last_heard = self5.incarnation.last_heard ∧
    c_pre6.incarnation.keep_alive_from = self5.incarnation.keep_alive_from ∧ c_pre6.incarnation.outstanding_since = self5.incarnation.outstanding_since ∧
    c_pre6.reopen = self5.reopen ∧ c_pre6.incarnation.send_cold.rxt = self5.incarnation.send_cold.rxt ∧
    c_pre6.incarnation.timers.time_wait = self5.incarnation.timers.time_wait ∧ c_pre6.incarnation.timers.ack = self5.incarnation.timers.ack ∧
    c_pre6.incarnation.timers.idle = self5.incarnation.timers.idle ∧
    (c_pre6.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (self5.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    timerReached c_pre6.incarnation.timers.retransmit now ≤ timerReached self5.incarnation.timers.retransmit now ∧
    c_pre6.incarnation.last_keep_alive = self5.incarnation.last_keep_alive := by
  obtain ⟨ts_st, ts_ao, ts_res, ts_kao, ts_snd, ts_rtt, ts_isn, ts_pr, ts_pa, ts_rst,
    ts_kms, ts_ums, ts_lh, ts_kaf, ts_os, ts_reo, ts_rxt, ⟨ts_tw, _⟩, ts_ack, ts_id, ts_cm, ts_ret, ts_lka⟩ := htup_all
  obtain ⟨hc6_eq, hc6_rxt, hc6_cm, hc6_pa⟩ := hs6_cold_f
  dsimp only
  refine ⟨by rw [hc6_eq]; exact ts_st, by rw [hc6_eq]; exact ts_ao, by rw [hc6_eq]; exact ts_res,
    by rw [hc6_eq]; exact ts_kao, by rw [hc6_eq]; exact ts_snd, by rw [hc6_eq]; exact ts_rtt,
    by rw [hc6_eq]; exact ts_isn, by rw [hc6_eq]; exact ts_pr, ?_, by rw [hc6_eq]; exact ts_rst,
    by rw [hc6_eq]; exact ts_kms, by rw [hc6_eq]; exact ts_ums, by rw [hc6_eq]; exact ts_lh,
    by rw [hc6_eq]; exact ts_kaf, by rw [hc6_eq]; exact ts_os, by rw [hc6_eq]; exact ts_reo,
    hc6_rxt.trans ts_rxt, by rw [hc6_eq]; exact ts_tw, by rw [hc6_eq]; exact ts_ack,
    by rw [hc6_eq]; exact ts_id, hc6_cm.trans ts_cm, by rw [hc6_eq]; exact ts_ret,
    by rw [hc6_eq]; exact ts_lka⟩
  rcases hc6_pa with h1 | ⟨h1, h2⟩
  · rw [h1]; exact ts_pa
  · rcases ts_pa with h3 | ⟨_, h4⟩
    · exact Or.inr ⟨h3.symm.trans h1, h2⟩
    · rw [h4] at h1; cases h1

theorem probeAnsBit_clear_reopen {B E : Type} (before after : conn.Conn B E)
    (wasReopened : before.reopen.from_tw = true)
    (cleared : after.reopen.from_tw = false) :
    probeAnsBit after < probeAnsBit before := by
  unfold probeAnsBit
  rw [cleared, wasReopened]
  cases after.incarnation.probe_answered <;> cases before.incarnation.probe_answered <;> decide

theorem sent_selected_fields {B E : Type}
    (c self1 self2 self3 self4 self5 : conn.Conn B E) (next1 max1 : U64)
    (hs1_eq : self1 =
      { c with incarnation.resend := self1.incarnation.resend, incarnation.congestion := self1.incarnation.congestion, incarnation.send_cold := self1.incarnation.send_cold })
    (hs2_eq : self2 = { self1 with
        incarnation.keep_alive_owed := self2.incarnation.keep_alive_owed, incarnation.probes_unanswered := self2.incarnation.probes_unanswered,
        incarnation.keep_alive_from := self2.incarnation.keep_alive_from, incarnation.outstanding_since := self2.incarnation.outstanding_since,
        incarnation.last_keep_alive := self2.incarnation.last_keep_alive })
    (hs3_eq : self3 = { self2 with
        incarnation.state := self3.incarnation.state, reopen := self3.reopen, incarnation.send := { self2.incarnation.send with fin := self3.incarnation.send.fin } })
    (hs4_eq : self4 = { self3 with incarnation.karn := self4.incarnation.karn })
    (hs5_eq : self5 = { self4 with
        incarnation.ack_owed := self5.incarnation.ack_owed, incarnation.last_ack_sent := self5.incarnation.last_ack_sent,
        incarnation.timers := { self4.incarnation.timers with ack := self5.incarnation.timers.ack },
        incarnation.send := { self4.incarnation.send with next := next1, max := max1 }, incarnation.recv := self5.incarnation.recv,
        incarnation.send_cold := { self4.incarnation.send_cold with
          first_syn_ack := self5.incarnation.send_cold.first_syn_ack } }) :
    self5.incarnation.state = self3.incarnation.state ∧ self5.incarnation.resend = self1.incarnation.resend ∧ self5.incarnation.send_cold.rxt = self1.incarnation.send_cold.rxt ∧
    self5.incarnation.keep_alive_owed = self2.incarnation.keep_alive_owed ∧ self5.incarnation.keep_alive_from = self2.incarnation.keep_alive_from ∧
    self5.incarnation.outstanding_since = self2.incarnation.outstanding_since ∧ self5.incarnation.probes_unanswered = self2.incarnation.probes_unanswered ∧
    self5.incarnation.send.iss = c.incarnation.send.iss ∧ self5.incarnation.send.una = c.incarnation.send.una ∧ self5.incarnation.send.next = next1 ∧
    self5.incarnation.send.max = max1 ∧ self5.incarnation.send.window = c.incarnation.send.window ∧
    self5.incarnation.rtt = c.incarnation.rtt ∧ self5.incarnation.isn = c.incarnation.isn ∧ self5.incarnation.probe_answered = c.incarnation.probe_answered ∧
    self5.reset = c.reset ∧ self5.settings.keep_alive_ms = c.settings.keep_alive_ms ∧
    self5.settings.user_timeout_ms = c.settings.user_timeout_ms ∧ self5.incarnation.last_heard = c.incarnation.last_heard ∧
    self5.reopen = self3.reopen ∧ self5.incarnation.timers.time_wait = c.incarnation.timers.time_wait ∧
    self5.incarnation.timers.retransmit = c.incarnation.timers.retransmit ∧ self5.incarnation.timers.idle = c.incarnation.timers.idle ∧
    (self5.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    self5.incarnation.last_keep_alive = self2.incarnation.last_keep_alive := by
  refine ⟨by rw [hs5_eq, hs4_eq], by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq],
    by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq], by rw [hs5_eq, hs4_eq, hs3_eq],
    by rw [hs5_eq, hs4_eq, hs3_eq], by rw [hs5_eq, hs4_eq, hs3_eq],
    by rw [hs5_eq, hs4_eq, hs3_eq], by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq],
    by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq], by rw [hs5_eq],
    by rw [hs5_eq], by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq],
    by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq], by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq],
    by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq], by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq],
    by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq], by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq],
    by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq], by rw [hs5_eq, hs4_eq],
    by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq], by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq],
    by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq], by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq],
    by rw [hs5_eq, hs4_eq, hs3_eq]⟩

/-- An owed ACK leaves the first fast retransmission pending. -/
theorem resend_waits_first_fast {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan)
    (state : row.incarnation.state = .Established ∨ row.incarnation.state = .FinWait1 ∨ row.incarnation.state = .FinWait2 ∨
      row.incarnation.state = .CloseWait ∨ row.incarnation.state = .Closing ∨ row.incarnation.state = .LastAck)
    (fast : row.incarnation.congestion.recovery = .Fast) (first : row.incarnation.resend = .First)
    (ack : plan.flags = arrive.ACK) (sequence : plan.seq = row.incarnation.send.max)
    (owed : row.incarnation.ack_owed = true) :
    output.Conn.resend_waits iR iM eR eM row plan = ok true := by
  unfold output.Conn.resend_waits
  rcases state with s | s | s | s | s | s <;>
    simp [ack, sequence, owed, s, fast, first, bind_ok]

theorem resend_waits_ack {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan)
    (run : output.Conn.resend_waits iR iM eR eM row plan = ok true) :
    row.incarnation.ack_owed = true ∧ plan.flags = arrive.ACK := by
  unfold output.Conn.resend_waits at run
  by_cases flags : plan.flags = arrive.ACK
  · cases owed : row.incarnation.ack_owed
    · by_cases seq : plan.seq = row.incarnation.send.max <;> simp [flags, seq, owed] at run
    · exact ⟨rfl, flags⟩
  · simp [flags] at run

theorem resent_frame {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (plan : output.Plan)
    (pending : row.incarnation.resend ≠ .No)
    (run : output.Conn.resent iR iM eR eM row plan.seq plan.text row.incarnation.send.max = ok after) :
    after = { row with incarnation.resend := after.incarnation.resend, incarnation.congestion := after.incarnation.congestion, incarnation.send_cold := after.incarnation.send_cold } ∧
    SendResendFrame row after plan := by
  unfold output.Conn.resent at run
  split at run
  · rename_i empty
    obtain rfl := ok_inj run
    refine ⟨rfl, Or.inr ⟨fun _ => rfl, fun _ => rfl, fun _ => Or.inl rfl, Or.inl ⟨rfl, ?_⟩⟩⟩
    by_cases t0 : plan.text = 0#u64
    · exact Or.inl t0
    · simp only [Bool.or_eq_true, decide_eq_true_eq, ge_iff_le, UScalar.le_equiv] at empty
      rcases empty with h | h
      · exact Or.inr (Or.inl h)
      · exact absurd (by simpa using h) t0
  · rename_i notEmpty
    have text : plan.text ≠ 0#u64 := fun zero => notEmpty (by simp [zero])
    obtain ⟨endPos, advance, run⟩ := bind_ok_inv run
    have endValue := add_ok_val64 plan.seq plan.text endPos advance
    have seqLt0 : plan.seq.val < row.incarnation.send.max.val := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, ge_iff_le, UScalar.le_equiv,
        not_le] at notEmpty
      exact notEmpty.1
    obtain ⟨⟨_, _⟩, _, run⟩ := bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨_, _, run⟩ := bind_ok_inv run
    cases resend : row.incarnation.resend with
    | No => exact (pending resend).elim
    | First =>
      simp only [resend, bind_ok, ↓reduceIte] at run
      obtain rfl := ok_inj run
      refine ⟨rfl, Or.inr ⟨?_, fun _ => rfl, ?_, Or.inr ⟨endValue, seqLt0, text, ?_⟩⟩⟩
      · intro impossible; simp [resend] at impossible
      · intro impossible; simp [resend] at impossible
      · rw [resend]; intro impossible; cases impossible
    | Lost =>
      simp only [resend, bind_ok, Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨_, _, run⟩ := bind_ok_inv run
      simp only [lift, bind_ok] at run
      split at run
      · obtain rfl := ok_inj run
        refine ⟨rfl, Or.inr ⟨?_, ?_, fun _ => Or.inl rfl, Or.inr ⟨endValue, seqLt0, text, ?_⟩⟩⟩
        · intro impossible; simp [resend] at impossible
        · intro impossible; simp [resend] at impossible
        · rw [resend]; intro impossible; cases impossible
      · rename_i keepCond
        have seqLt : plan.seq.val < row.incarnation.send.max.val := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, ge_iff_le, UScalar.le_equiv,
            not_le] at notEmpty
          exact notEmpty.1
        have budget : row.incarnation.send_cold.ep_seg_sent.val + 1 <
            row.incarnation.send_cold.ep_seg_budget.val := by
          have hlt : (core.num.U64.saturating_add row.incarnation.send_cold.ep_seg_sent 1#u64).val <
              row.incarnation.send_cold.ep_seg_budget.val := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at keepCond
            have := keepCond.2
            simp only [ge_iff_le, UScalar.le_equiv, not_le] at this
            exact this
          have hmax : UScalar.max .U64 = 18446744073709551615 := by
            rw [UScalar.max_def]; simp [UScalarTy.numBits]
          rw [core.num.U64.saturating_add_val_eq, hmax] at hlt
          have hb : row.incarnation.send_cold.ep_seg_budget.val ≤ 18446744073709551615 := by
            scalar_tac
          change min 18446744073709551615 (row.incarnation.send_cold.ep_seg_sent.val + (1#u64).val) <
            row.incarnation.send_cold.ep_seg_budget.val at hlt
          have h1 : (1#u64).val = 1 := rfl
          rw [h1] at hlt
          omega
        obtain rfl := ok_inj run
        refine ⟨rfl, Or.inr ⟨?_, ?_, fun _ => Or.inr ⟨rfl, text, fun _ => endValue, budget, seqLt⟩,
          Or.inr ⟨endValue, seqLt, text, ?_⟩⟩⟩
        · intro impossible
          rw [resend] at impossible
          cases impossible
        · intro impossible
          rw [resend] at impossible
          cases impossible
        · rw [resend]; intro impossible; cases impossible

/-- `Conn::resent` keeps the largest flight segment and the Limited Transmit count and credit. -/
private theorem resent_cold_counts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (start text prevMax : U64)
    (h : output.Conn.resent iR iM eR eM c start text prevMax = ok c') :
    c'.incarnation.send_cold.largest_flight_segment = c.incarnation.send_cold.largest_flight_segment ∧
    c'.incarnation.send_cold.limited_sent = c.incarnation.send_cold.limited_sent ∧
    c'.incarnation.send_cold.limited_credit = c.incarnation.send_cold.limited_credit ∧
    c'.incarnation.congestion.cwnd = c.incarnation.congestion.cwnd := by
  unfold output.Conn.resent at h
  split at h
  · obtain rfl := ok_inj h; exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    split at h
    · obtain rfl := ok_inj h; exact ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h <;> (obtain rfl := ok_inj h; exact ⟨rfl, rfl, rfl, rfl⟩)

/-- The first send step keeps the largest flight segment and the Limited Transmit count and
credit. -/
theorem sent_resent_cold {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c self1 : conn.Conn B E) (built : output.Built) (plan : output.Plan)
    (r0 : conn.Resend) (b0 : Bool) (hr0_eq : r0 = c.incarnation.resend)
    (hs1 : (if b0 = true then ok ({ c with incarnation.resend := r0 }, built.plan)
      else do
        let self2 ←
          if built.plan.text > 0#u64 then
            output.Conn.resent iR iM eR eM { c with incarnation.resend := r0 }
              built.plan.seq built.plan.text c.incarnation.send.max
          else do
            let kept ← output.Conn.resend_waits iR iM eR eM { c with incarnation.resend := r0 } built.plan
            if kept then ok { c with incarnation.resend := r0 }
            else
              output.Conn.resent iR iM eR eM { c with incarnation.resend := r0 }
                built.plan.seq built.plan.text c.incarnation.send.max
        ok (self2, built.plan)) = ok (self1, plan)) :
    self1.incarnation.send_cold.largest_flight_segment = c.incarnation.send_cold.largest_flight_segment ∧
    self1.incarnation.send_cold.limited_sent = c.incarnation.send_cold.limited_sent ∧
    self1.incarnation.send_cold.limited_credit = c.incarnation.send_cold.limited_credit ∧
    self1.incarnation.congestion.cwnd = c.incarnation.congestion.cwnd := by
  cases b0 with
  | true =>
    simp only [↓reduceIte] at hs1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs1)
    exact ⟨rfl, rfl, rfl, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hs1
    obtain ⟨self2, selected, hs1⟩ := bind_ok_inv hs1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs1)
    have same : { c with incarnation.resend := r0 } = c := by rw [hr0_eq]
    rw [same] at selected
    split at selected
    · exact resent_cold_counts iR iM eR eM _ _ _ _ _ selected
    · obtain ⟨kept, _, result⟩ := bind_ok_inv selected
      cases kept
      · exact resent_cold_counts iR iM eR eM _ _ _ _ _ result
      · obtain rfl := ok_inj result
        exact ⟨rfl, rfl, rfl, rfl⟩

/-- The recovery bookkeeping `Conn::resent` leaves alone: the previous loss window, the
episode's flight, budget, count, last send and round ends, and the congestion state. -/
def ResentCongKeep {B E : Type} (c c' : conn.Conn B E) : Prop :=
  c'.incarnation.send_cold.prev_loss_start = c.incarnation.send_cold.prev_loss_start ∧
  c'.incarnation.send_cold.prev_loss_end = c.incarnation.send_cold.prev_loss_end ∧
  c'.incarnation.send_cold.loss_flight = c.incarnation.send_cold.loss_flight ∧
  c'.incarnation.send_cold.ep_seg_budget = c.incarnation.send_cold.ep_seg_budget ∧
  c'.incarnation.send_cold.ep_seg_sent = c.incarnation.send_cold.ep_seg_sent ∧
  c'.incarnation.send_cold.ep_last_seq = c.incarnation.send_cold.ep_last_seq ∧
  (c'.incarnation.send_cold.ep_min_until, c'.incarnation.send_cold.ep_round_until) =
    (c.incarnation.send_cold.ep_min_until, c.incarnation.send_cold.ep_round_until) ∧
  c'.incarnation.congestion = c.incarnation.congestion ∧
  c'.incarnation.send_cold.ep_partial = c.incarnation.send_cold.ep_partial

private theorem resent_cong_keep {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (start text prevMax : U64)
    (h : output.Conn.resent iR iM eR eM c start text prevMax = ok c') :
    ResentCongKeep c c' := by
  unfold output.Conn.resent at h
  split at h
  · obtain rfl := ok_inj h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨r, _⟩, hr, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hrep : { c.incarnation.congestion with repair := r } = c.incarnation.congestion := by
      cases hc : c.incarnation.congestion.repair <;> rw [hc] at hr <;>
        obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hr) <;> rw [← hc]
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    split at h
    · obtain rfl := ok_inj h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hrep, rfl⟩
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h <;> (obtain rfl := ok_inj h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hrep, rfl⟩)

/-- The first send step keeps the recovery bookkeeping (`ResentCongKeep`). -/
theorem sent_resent_cong {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c self1 : conn.Conn B E) (built : output.Built) (plan : output.Plan)
    (r0 : conn.Resend) (b0 : Bool) (hr0_eq : r0 = c.incarnation.resend)
    (hs1 : (if b0 = true then ok ({ c with incarnation.resend := r0 }, built.plan)
      else do
        let self2 ←
          if built.plan.text > 0#u64 then
            output.Conn.resent iR iM eR eM { c with incarnation.resend := r0 }
              built.plan.seq built.plan.text c.incarnation.send.max
          else do
            let kept ← output.Conn.resend_waits iR iM eR eM { c with incarnation.resend := r0 } built.plan
            if kept then ok { c with incarnation.resend := r0 }
            else
              output.Conn.resent iR iM eR eM { c with incarnation.resend := r0 }
                built.plan.seq built.plan.text c.incarnation.send.max
        ok (self2, built.plan)) = ok (self1, plan)) :
    ResentCongKeep c self1 := by
  cases b0 with
  | true =>
    simp only [↓reduceIte] at hs1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs1)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hs1
    obtain ⟨self2, selected, hs1⟩ := bind_ok_inv hs1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs1)
    have same : { c with incarnation.resend := r0 } = c := by rw [hr0_eq]
    rw [same] at selected
    split at selected
    · exact resent_cong_keep iR iM eR eM _ _ _ _ _ selected
    · obtain ⟨kept, _, result⟩ := bind_ok_inv selected
      cases kept
      · exact resent_cong_keep iR iM eR eM _ _ _ _ _ result
      · obtain rfl := ok_inj result
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

open Classical in
/-- Step 2 of `output.Conn.sent`: `Conn::idle_sent` when the idle timers run. -/
theorem sent_idle_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c self1 self2 : conn.Conn B E) (built : output.Built) (now : U64) (idle : Bool)
    (hs1_eq : self1 = { c with
      incarnation.resend := self1.incarnation.resend, incarnation.congestion := self1.incarnation.congestion, incarnation.send_cold := self1.incarnation.send_cold })
    (hidle_iff : idle = true ↔ c.incarnation.idle = conn.Idle.On)
    (hs2 : (if idle = true then alive.Conn.idle_sent iR iM eR eM self1 built.plan now
      else ok self1) = ok self2) :
    self2 = { self1 with
      incarnation.keep_alive_owed := self2.incarnation.keep_alive_owed, incarnation.probes_unanswered := self2.incarnation.probes_unanswered,
      incarnation.keep_alive_from := self2.incarnation.keep_alive_from, incarnation.outstanding_since := self2.incarnation.outstanding_since,
        incarnation.last_keep_alive := self2.incarnation.last_keep_alive } ∧
    (self2.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∨
     (c.incarnation.keep_alive_owed = conn.KeepAlive.Owed ∧ self2.incarnation.keep_alive_owed = conn.KeepAlive.No)) ∧
    (c.incarnation.idle = .On →
      (((built.plan.seq.val < c.incarnation.send.next.val ∧ built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8) →
        self2.incarnation.keep_alive_owed = .No ∧ self2.incarnation.keep_alive_from = now ∧ 0 < self2.incarnation.probes_unanswered.val) ∧
       (¬ (built.plan.seq.val < c.incarnation.send.next.val ∧ built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8) →
        self2.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧ self2.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
        self2.incarnation.probes_unanswered = c.incarnation.probes_unanswered ∧
        self2.incarnation.last_keep_alive = c.incarnation.last_keep_alive)) ∧
      (((0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) ∧ c.incarnation.send.max = c.incarnation.send.una) → self2.incarnation.outstanding_since = now) ∧
      (¬ ((0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) ∧ c.incarnation.send.max = c.incarnation.send.una) →
        self2.incarnation.outstanding_since = c.incarnation.outstanding_since)) ∧
    self2.incarnation.last_keep_alive =
      if c.incarnation.idle = .On ∧ (built.plan.seq.val < c.incarnation.send.next.val ∧ built.plan.text = 0#u64 ∧
        (built.plan.flags &&& arrive.FIN) = 0#u8) then now
      else c.incarnation.last_keep_alive := by
  set syn_fin := built.plan.flags &&& (arrive.SYN ||| arrive.FIN)
  cases idle with
  | false =>
    have hoff : c.incarnation.idle ≠ .On := fun hon => by have := hidle_iff.2 hon; cases this
    simp only [Bool.false_eq_true, ↓reduceIte] at hs2
    obtain rfl := ok_inj hs2
    exact ⟨rfl, Or.inl (by rw [hs1_eq]), fun hon => absurd hon hoff,
      by rw [ite_eq_right (fun h => hoff h.1), hs1_eq]⟩
  | true =>
    have hon : c.incarnation.idle = .On := hidle_iff.1 rfl
    simp only [↓reduceIte, TcpLayerTopTimersEmitSent.idle_sent_spec] at hs2
    obtain rfl := ok_inj hs2
    have hpr_pos : 0 < (core.num.U8.saturating_add self1.incarnation.probes_unanswered 1#u8).val := by
      rw [core.num.U8.saturating_add_val_eq]
      simp only [U8.max, UScalar.max, UScalar.cMax, U8.numBits, UScalarTy.numBits]
      have h1 : (1#u8 : U8).val = 1 := rfl
      omega
    refine ⟨rfl, ?_, fun _ => ⟨⟨fun hc => ?_, fun hnc => ?_⟩, fun hc => ?_, fun hnc => ?_⟩, ?_⟩
    · dsimp only
      split
      · cases h1 : c.incarnation.keep_alive_owed
        · exact Or.inl rfl
        · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl (by rw [hs1_eq])
    · have hsn : self1.incarnation.send.next = c.incarnation.send.next := by rw [hs1_eq]
      dsimp only; rw [hsn]; simp [hc, hpr_pos]
    · have hsn : self1.incarnation.send.next = c.incarnation.send.next := by rw [hs1_eq]
      have hka1 : self1.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed := by rw [hs1_eq]
      have hkf1 : self1.incarnation.keep_alive_from = c.incarnation.keep_alive_from := by rw [hs1_eq]
      have hpu1 : self1.incarnation.probes_unanswered = c.incarnation.probes_unanswered := by rw [hs1_eq]
      have hlk1 : self1.incarnation.last_keep_alive = c.incarnation.last_keep_alive := by rw [hs1_eq]
      dsimp only; rw [hsn]; simp [hnc, hka1, hkf1, hpu1, hlk1]
    · have hsm : self1.incarnation.send.max = c.incarnation.send.max := by rw [hs1_eq]
      have hsu : self1.incarnation.send.una = c.incarnation.send.una := by rw [hs1_eq]
      have ht : (decide (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) &&
          decide (c.incarnation.send.max = c.incarnation.send.una)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hc.1, hc.2⟩
      dsimp only; rw [hsm, hsu, ht]; rfl
    · have hsm : self1.incarnation.send.max = c.incarnation.send.max := by rw [hs1_eq]
      have hsu : self1.incarnation.send.una = c.incarnation.send.una := by rw [hs1_eq]
      have hos1 : self1.incarnation.outstanding_since = c.incarnation.outstanding_since := by rw [hs1_eq]
      dsimp only; rw [hsm, hsu]
      have hf : (decide (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) &&
          decide (c.incarnation.send.max = c.incarnation.send.una)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_cases h1 : 0 < built.plan.text.val ∨ syn_fin ≠ 0#u8
        · right; intro h2; exact hnc ⟨h1, h2⟩
        · left; exact h1
      rw [hf]; exact hos1
    · have hsn : self1.incarnation.send.next = c.incarnation.send.next := by rw [hs1_eq]
      have hlk1 : self1.incarnation.last_keep_alive = c.incarnation.last_keep_alive := by rw [hs1_eq]
      dsimp only
      rw [hsn, hlk1]
      by_cases hk : built.plan.seq.val < c.incarnation.send.next.val ∧ built.plan.text = 0#u64 ∧
          (built.plan.flags &&& arrive.FIN) = 0#u8
      · simp [hk, hon]
      · simp [hk]

end TcpLayerTopTimersBurstSent
