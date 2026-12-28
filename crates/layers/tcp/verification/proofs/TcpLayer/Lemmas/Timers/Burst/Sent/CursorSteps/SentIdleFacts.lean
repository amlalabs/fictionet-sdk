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
import TcpLayer.Lemmas.Row.IdleProbeFar
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.Sent.Bits
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Fields
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Effect.Output.ResendWaits
import TcpLayer.Effect.Output.Sent
import TcpLayer.Effect.Output.Resent
import TcpLayer.Lemmas.Timers.Emit.Sent.SentColdRetryFields

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows
open TcpLayerStepClock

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
    c'.incarnation.send_cold.timer_resent = c.incarnation.send_cold.timer_resent ∧
    c'.incarnation.send_cold.iw_sent = c.incarnation.send_cold.iw_sent ∧
    c'.incarnation.send_cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
    c'.incarnation.send_cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
    c'.incarnation.send_cold.prev_loss_end = c.incarnation.send_cold.prev_loss_end := by
  cases (TcpEffect.resent_effect iR iM eR eM c start text prevMax c').mp h <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `Conn::arm_idle` keeps the congestion state. -/
theorem arm_idle_congestion {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E)
    (h : alive.Conn.arm_idle iR iM eR eM row = ok row') :
    row'.congestion = row.incarnation.congestion := by
  rw [TcpEffect.arm_idle_eq] at h
  obtain rfl := ok_inj h; rfl

/-- With no flight, an armed, unheld retransmission timer belongs to the first deferred
handover, and without one the probe clock is off. -/
structure QuietClocks {B E : Type} (row : conn.Conn B E) : Prop where
  handoff : row.send.una = row.send.max → row.timers.retransmit ≠ seq.FAR →
    row.ecn.timer_hold = false → row.retrans.first_handoff = .Deferred
  probe : TcpLayerTopRowRecovery.IdleProbeFar row

/-- The idle rearm reads whether the send still waits for delivery and where that wait began. -/
structure SentUserClock {B E : Type} (before after : conn.Conn B E) (now : U64) : Prop where
  waiting : TcpEffect.undelivered before = true → TcpEffect.undelivered after = true
  keeps : TcpEffect.undelivered before = true → after.retrans.retry_since = before.retrans.retry_since
  starts : TcpEffect.undelivered after = true → ¬ TcpEffect.undelivered before = true →
    after.retrans.retry_since = now
  since : HasFourTuple before.state → TcpEffect.undelivered after = true →
    TcpEffect.undeliveredSince after = now ∨ TcpEffect.undeliveredSince after = seq.FAR ∨
      TcpEffect.undelivered before = true ∧
        TcpEffect.undeliveredSince after = TcpEffect.undeliveredSince before

theorem sent_user_clock {B E : Type} {before after self5 : conn.Conn B E}
    {endSeq now : U64} {plan : output.Plan}
    (quiet : QuietClocks before)
    (ordered : before.send.una.val ≤ before.send.max.val)
    (seqLe : plan.seq.val ≤ before.send.max.val)
    (una : after.send.una = before.send.una)
    (iss : after.send.iss = before.send.iss)
    (window : after.send.window = before.send.window)
    (probe : after.retrans.probe_since = before.retrans.probe_since ∨
      before.retrans.probe_since = seq.FAR ∧ after.retrans.probe_since = now)
    (maxSent : after.send.max.val = max endSeq.val before.send.max.val)
    (innerUna : self5.send.una = before.send.una)
    (innerTimer : self5.timers.retransmit = before.timers.retransmit)
    (innerHold : self5.ecn.timer_hold = before.ecn.timer_hold)
    (innerHandoff : self5.retrans.first_handoff = before.retrans.first_handoff)
    (innerClock : self5.retrans.retry_since = before.retrans.retry_since)
    (markerBefore : after.retrans.first_handoff = .Deferred → before.retrans.first_handoff = .Deferred)
    (markerKept : endSeq.val ≤ before.send.max.val →
      after.retrans.first_handoff = before.retrans.first_handoff)
    (clock :
      ((endSeq ≠ plan.seq ∧ self5.retrans.first_handoff = .None ∧
        (self5.timers.retransmit = seq.FAR ∨ self5.ecn.timer_hold = true) ∧
        before.send.max = self5.send.una) → after.retrans.retry_since = now) ∧
      (¬ (endSeq ≠ plan.seq ∧ self5.retrans.first_handoff = .None ∧
        (self5.timers.retransmit = seq.FAR ∨ self5.ecn.timer_hold = true) ∧
        before.send.max = self5.send.una) → after.retrans.retry_since = self5.retrans.retry_since)) :
    SentUserClock before after now := by
  have flight (more : before.send.una.val < max endSeq.val before.send.max.val) :
      TcpEffect.undelivered after = true :=
    TcpEffect.undelivered_of_outstanding (by rw [una, maxSent]; exact more)
  have idle (new : ¬ TcpEffect.undelivered before = true) :
      before.send.una = before.send.max ∧ before.retrans.first_handoff = .None := by
    refine ⟨UScalar.eq_of_val_eq (Nat.le_antisymm ordered (Nat.le_of_not_lt fun h =>
      new (TcpEffect.undelivered_of_outstanding h))), ?_⟩
    cases mark : before.retrans.first_handoff with
    | None => rfl
    | Deferred => exact (new (TcpEffect.undelivered_iff.mpr (.inr mark))).elim
  have keeps (waiting : TcpEffect.undelivered before = true) :
      after.retrans.retry_since = before.retrans.retry_since := by
    refine (clock.2 ?_).trans innerClock
    rintro ⟨_, fresh, _, empty⟩
    rw [innerHandoff] at fresh
    rw [innerUna] at empty
    rcases TcpEffect.undelivered_iff.mp waiting with outstanding | deferred
    · rw [empty] at outstanding
      exact Nat.lt_irrefl _ outstanding
    · cases fresh.symm.trans deferred
  have starts (waiting : TcpEffect.undelivered after = true) (new : ¬ TcpEffect.undelivered before = true) :
      after.retrans.retry_since = now := by
    obtain ⟨empty, fresh⟩ := idle new
    have grow : before.send.max.val < endSeq.val := by
      rcases TcpEffect.undelivered_iff.mp waiting with outstanding | deferred
      · rw [una, maxSent, empty] at outstanding
        omega
      · exact (new (TcpEffect.undelivered_iff.mpr (.inr (markerBefore deferred)))).elim
    have timer : before.timers.retransmit = seq.FAR ∨ before.ecn.timer_hold = true := by
      by_cases stopped : before.timers.retransmit = seq.FAR
      · exact .inl stopped
      · cases held : before.ecn.timer_hold with
        | true => exact .inr rfl
        | false => exact (conn.FirstHandoff.noConfusion (fresh.symm.trans (quiet.handoff empty stopped held)))
    apply clock.1
    refine ⟨fun eq => ?_, innerHandoff.trans fresh, by rw [innerTimer, innerHold]; exact timer,
      empty.symm.trans innerUna.symm⟩
    rw [eq] at grow
    exact Nat.not_lt.mpr seqLe grow
  refine ⟨fun waiting => ?_, keeps, starts, fun four waiting => ?_⟩
  · rcases TcpEffect.undelivered_iff.mp waiting with outstanding | deferred
    · exact flight (outstanding.trans_le (Nat.le_max_right _ _))
    · by_cases grew : before.send.max.val < endSeq.val
      · exact flight ((ordered.trans_lt grew).trans_le (Nat.le_max_left _ _))
      · exact TcpEffect.undelivered_iff.mpr (.inr ((markerKept (Nat.le_of_not_lt grew)).trans deferred))
  · have off (new : ¬ TcpEffect.undelivered before = true) (shut : before.send.window = 0#u64) :=
      quiet.probe four (idle new).1 (.inl ⟨shut, (idle new).2⟩)
    unfold TcpEffect.undeliveredSince
    grind

open Classical in
theorem userTimeoutDeadline_noncl {B E : Type} (row : conn.Conn B E)
    (hums : row.settings.user_timeout_ms ≠ seq.FAR)
    (hncl : row.incarnation.state ≠ .Closed) (hnli : row.incarnation.state ≠ .Listen) (hntw : row.incarnation.state ≠ .TimeWait) :
    userTimeoutDeadline row =
      if row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes ∧
         (row.incarnation.send.una == row.incarnation.send.iss) = false
      then seq.FAR.val
      else if TcpEffect.undelivered row = true then
        if TcpEffect.halfOpenPassive row = true then
          if row.incarnation.retrans.retransmissions = 0#u8 then seq.FAR.val
          else if TcpEffect.resendLeft row then min (row.incarnation.retrans.retry_since.val + row.settings.user_timeout_ms.val) seq.FAR.val
            else max (min (row.incarnation.retrans.retry_since.val + row.settings.user_timeout_ms.val) seq.FAR.val)
              (TcpEffect.resendUntil row).val
        else min ((TcpEffect.undeliveredSince row).val + row.settings.user_timeout_ms.val) seq.FAR.val
      else if row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val then
        max (min (row.incarnation.idle_timeout_from.val + row.settings.user_timeout_ms.val) seq.FAR.val)
          (min (row.incarnation.keep_alive_from.val + TcpEffect.fullMs (min row.incarnation.rtt.rto.val seq.FAR.val)) seq.FAR.val)
      else seq.FAR.val := by
  cases state : row.incarnation.state <;> cases answered : row.incarnation.probe_answered <;>
    simp [userTimeoutDeadline, conn.Conn.state, conn.Conn.send, conn.Conn.probe_answered,
      conn.Conn.user_timeout_ms, conn.Conn.keep_alive_ms, conn.Conn.retrans,
      conn.Conn.probes_unanswered, conn.Conn.last_heard, conn.Conn.keep_alive_from,
      conn.Conn.rtt, state, answered, hums] at hncl hnli hntw ⊢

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
    (h : ok (TcpEffect.sentFinalRow self8 b_mt) = ok c1) :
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
      rw [TcpEffect.settle_eq] at ht1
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
  have hc1_eq : c1 = { self7 with owes := c1.owes } := by
    obtain rfl := (ok_inj h).symm
    unfold TcpEffect.sentFinalRow
    split <;> rw [hs8_eq]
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
    (h : ok (TcpEffect.sentFinalRow self8 b_mt) = ok c1) :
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
    (now pers1 end1 prevMax : U64) (plan : output.Plan) (c_tup self6_cold self5 : conn.Conn B E)
    (htup_all :
      c_tup.incarnation.state = self5.incarnation.state ∧ c_tup.incarnation.ack_owed = self5.incarnation.ack_owed ∧
      c_tup.incarnation.resend = self5.incarnation.resend ∧ c_tup.incarnation.keep_alive_owed = self5.incarnation.keep_alive_owed ∧
      c_tup.incarnation.send = self5.incarnation.send ∧ c_tup.incarnation.rtt = self5.incarnation.rtt ∧ c_tup.incarnation.isn = self5.incarnation.isn ∧
      c_tup.incarnation.probes_unanswered = self5.incarnation.probes_unanswered ∧
      (c_tup.incarnation.probe_answered = self5.incarnation.probe_answered ∨
        (self5.incarnation.probe_answered = conn.Answered.Yes ∧ c_tup.incarnation.probe_answered = conn.Answered.No)) ∧
      c_tup.reset = self5.reset ∧ c_tup.settings.keep_alive_ms = self5.settings.keep_alive_ms ∧
      c_tup.settings.user_timeout_ms = self5.settings.user_timeout_ms ∧
      (c_tup.incarnation.last_heard, c_tup.incarnation.idle_timeout_from) =
        (self5.incarnation.last_heard, self5.incarnation.idle_timeout_from) ∧
      c_tup.incarnation.keep_alive_from = self5.incarnation.keep_alive_from ∧ (((end1 ≠ plan.seq ∧ self5.incarnation.retrans.first_handoff = .None ∧
          (self5.incarnation.timers.retransmit = seq.FAR ∨ self5.incarnation.ecn.timer_hold = true) ∧
          prevMax = self5.incarnation.send.una) →
        c_tup.incarnation.retrans.retry_since = now ∧
          c_tup.incarnation.retrans.r1_advised = false ∧ c_tup.incarnation.retrans.retransmissions = 0#u8) ∧
      (¬ (end1 ≠ plan.seq ∧ self5.incarnation.retrans.first_handoff = .None ∧
          (self5.incarnation.timers.retransmit = seq.FAR ∨ self5.incarnation.ecn.timer_hold = true) ∧
          prevMax = self5.incarnation.send.una) →
        c_tup.incarnation.retrans.retry_since = self5.incarnation.retrans.retry_since)) ∧
      c_tup.reopen = self5.reopen ∧ c_tup.incarnation.send_cold.rxt = self5.incarnation.send_cold.rxt ∧
      (c_tup.incarnation.timers.time_wait = self5.incarnation.timers.time_wait ∧
        c_tup.incarnation.tw_at_far = self5.incarnation.tw_at_far) ∧ c_tup.incarnation.timers.ack = self5.incarnation.timers.ack ∧
      c_tup.incarnation.timers.idle = self5.incarnation.timers.idle ∧
      (c_tup.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (self5.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      timerReached c_tup.incarnation.timers.retransmit now ≤ timerReached self5.incarnation.timers.retransmit now ∧
      c_tup.incarnation.last_keep_alive = self5.incarnation.last_keep_alive)
    (coldRetry : self6_cold.incarnation.retrans.retry_since = c_tup.incarnation.retrans.retry_since)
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
    c_pre6.settings.user_timeout_ms = self5.settings.user_timeout_ms ∧
      (c_pre6.incarnation.last_heard, c_pre6.incarnation.idle_timeout_from) =
        (self5.incarnation.last_heard, self5.incarnation.idle_timeout_from) ∧
    c_pre6.incarnation.keep_alive_from = self5.incarnation.keep_alive_from ∧ (((end1 ≠ plan.seq ∧ self5.incarnation.retrans.first_handoff = .None ∧
          (self5.incarnation.timers.retransmit = seq.FAR ∨ self5.incarnation.ecn.timer_hold = true) ∧
          prevMax = self5.incarnation.send.una) →
        c_pre6.incarnation.retrans.retry_since = now) ∧
      (¬ (end1 ≠ plan.seq ∧ self5.incarnation.retrans.first_handoff = .None ∧
          (self5.incarnation.timers.retransmit = seq.FAR ∨ self5.incarnation.ecn.timer_hold = true) ∧
          prevMax = self5.incarnation.send.una) →
        c_pre6.incarnation.retrans.retry_since = self5.incarnation.retrans.retry_since)) ∧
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
    by rw [hc6_eq]; exact ts_kaf, ⟨fun reset => coldRetry.trans (ts_os.1 reset).1, fun kept => coldRetry.trans (ts_os.2 kept)⟩, by rw [hc6_eq]; exact ts_reo,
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
    (c self1 self2 self3 self4 self5 : conn.Conn B E) (next1 max1 cwnd reduced : U64)
    (hs1_eq : self1 =
      { c with
        incarnation.resend := self1.incarnation.resend, incarnation.congestion := self1.incarnation.congestion,
        incarnation.wait_v6 := 0#u128, incarnation.send_cold := self1.incarnation.send_cold, flight := self1.flight })
    (hs2_eq : self2 = { self1 with
        incarnation.keep_alive_owed := self2.incarnation.keep_alive_owed, incarnation.probes_unanswered := self2.incarnation.probes_unanswered,
        incarnation.keep_alive_from := self2.incarnation.keep_alive_from,
        incarnation.last_keep_alive := self2.incarnation.last_keep_alive })
    (hs3_eq : self3 = { self2 with
        incarnation.state := self3.incarnation.state, reopen := self3.reopen, incarnation.send := { self2.incarnation.send with fin := self3.incarnation.send.fin }, flight := self3.flight })
    (hs4_eq : self4 = { self3 with incarnation.karn := self4.incarnation.karn })
    (hs5_eq : self5 = { self4 with
        incarnation.ack_owed := self5.incarnation.ack_owed, incarnation.last_ack_sent := self5.incarnation.last_ack_sent,
        incarnation.timers := { self4.incarnation.timers with ack := self5.incarnation.timers.ack },
        incarnation.send := { self4.incarnation.send with next := next1, max := max1 }, incarnation.recv := self5.incarnation.recv,
        incarnation.congestion.cwnd := cwnd, incarnation.ecn.reduced_until := reduced,
        incarnation.send_cold := { self4.incarnation.send_cold with
          first_syn_ack := self5.incarnation.send_cold.first_syn_ack }, flight := self5.flight }) :
    self5.incarnation.state = self3.incarnation.state ∧ self5.incarnation.resend = self1.incarnation.resend ∧ self5.incarnation.send_cold.rxt = self1.incarnation.send_cold.rxt ∧
    self5.incarnation.keep_alive_owed = self2.incarnation.keep_alive_owed ∧ self5.incarnation.keep_alive_from = self2.incarnation.keep_alive_from ∧
    self5.incarnation.retrans.retry_since = self2.incarnation.retrans.retry_since ∧ self5.incarnation.probes_unanswered = self2.incarnation.probes_unanswered ∧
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
    (ack : plan.flags = arrive.ACK) (sequence : plan.seq = TcpEffect.emptySeqOf row.incarnation.send)
    (owed : row.incarnation.ack_owed = true) :
    output.Conn.resend_waits iR iM eR eM row plan = ok true := by
  apply (TcpEffect.resend_waits_effect iR iM eR eM row plan true).mpr
  apply TcpEffect.ResendWaitsRun.fast_first
  · unfold TcpEffect.resendWaitsEligible TcpEffect.resendWaitsState
    rcases state with s | s | s | s | s | s <;>
      simp [ack, sequence, owed, s]
  · unfold TcpEffect.resendWaitsFastFirst
    simp [fast, first]

theorem resend_waits_ack {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan)
    (run : output.Conn.resend_waits iR iM eR eM row plan = ok true) :
    row.incarnation.ack_owed = true ∧ plan.flags = arrive.ACK := by
  have eligible {answer : Bool}
      (answerRun : TcpEffect.ResendWaitsRun iR iM eR eM row plan answer)
      (hit : answer = true) : TcpEffect.resendWaitsEligible row plan = true := by
    match answerRun with
    | .ineligible .. => cases hit
    | .fast_first (elig := elig) .. | .planned (elig := elig) .. => exact elig
  have read := eligible ((TcpEffect.resend_waits_effect iR iM eR eM row plan true).mp run) rfl
  simp only [TcpEffect.resendWaitsEligible, Bool.and_eq_true, decide_eq_true_eq] at read
  obtain ⟨⟨⟨flags, _⟩, owed⟩, _⟩ := read
  exact ⟨owed, flags⟩

theorem resent_frame {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (plan : output.Plan)
    (pending : row.incarnation.resend ≠ .No)
    (run : output.Conn.resent iR iM eR eM row plan.seq plan.text row.incarnation.send.max = ok after) :
    after = { row with incarnation.resend := after.incarnation.resend, incarnation.congestion := after.incarnation.congestion, incarnation.send_cold := after.incarnation.send_cold } ∧
    SendResendFrame row after plan := by
  match (TcpEffect.resent_effect iR iM eR eM row plan.seq plan.text row.incarnation.send.max after).mp run with
  | .not_resend empty =>
    refine ⟨rfl, Or.inr ⟨fun _ => rfl, fun _ => rfl, fun _ => Or.inl rfl, Or.inl ⟨rfl, ?_⟩⟩⟩
    by_cases t0 : plan.text = 0#u64
    · exact Or.inl t0
    · simp only [Bool.or_eq_true, decide_eq_true_eq, ge_iff_le, UScalar.le_equiv] at empty
      rcases empty with h | h
      · exact Or.inr (Or.inl h)
      · exact absurd (by simpa using h) t0
  | .first (endSeq := endPos) notEmpty advance was_first =>
    have text : plan.text ≠ 0#u64 := fun zero => by simp [zero] at notEmpty
    have endValue := add_ok_val64 plan.seq plan.text endPos advance
    have seqLt0 : plan.seq.val < row.incarnation.send.max.val := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, ge_iff_le, UScalar.le_equiv,
        not_le] at notEmpty
      exact notEmpty.1
    refine ⟨rfl, Or.inr ⟨?_, fun _ => rfl, ?_, Or.inr ⟨endValue, seqLt0, text, ?_⟩⟩⟩
    · intro impossible; simp [was_first] at impossible
    · intro impossible; simp [was_first] at impossible
    · rw [was_first]; intro impossible; cases impossible
  | .other (endSeq := endPos) (room' := room') notEmpty advance not_first _ =>
    have was_lost : row.incarnation.resend = .Lost := by
      cases resend : row.incarnation.resend with
      | No => exact (pending resend).elim
      | First => exact (not_first resend).elim
      | Lost => rfl
    have text : plan.text ≠ 0#u64 := fun zero => by simp [zero] at notEmpty
    have endValue := add_ok_val64 plan.seq plan.text endPos advance
    have seqLt : plan.seq.val < row.incarnation.send.max.val := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, ge_iff_le, UScalar.le_equiv,
        not_le] at notEmpty
      exact notEmpty.1
    by_cases keepCond :
        (decide (room' < row.incarnation.congestion.mss) ||
          decide (core.num.U64.saturating_add row.incarnation.send_cold.ep_seg_sent 1#u64 ≥
            row.incarnation.send_cold.ep_seg_budget)) = true
    · have hres_no : (TcpEffect.resentLostRow row endPos plan.text room').incarnation.resend = .No := by
        simp only [TcpEffect.resentLostRow, keepCond, ↓reduceIte]
      refine ⟨rfl, Or.inr ⟨?_, ?_, fun _ => Or.inl hres_no, Or.inr ⟨endValue, seqLt, text, ?_⟩⟩⟩
      · intro impossible; simp [was_lost] at impossible
      · intro impossible; simp [was_lost] at impossible
      · rw [was_lost]; intro impossible; cases impossible
    · have hres_lost : (TcpEffect.resentLostRow row endPos plan.text room').incarnation.resend = .Lost := by
        simp only [TcpEffect.resentLostRow, keepCond, Bool.false_eq_true, ↓reduceIte]
        exact was_lost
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
      refine ⟨rfl, Or.inr ⟨?_, ?_, fun _ => Or.inr ⟨hres_lost, text, fun _ => endValue, budget, seqLt⟩,
        Or.inr ⟨endValue, seqLt, text, ?_⟩⟩⟩
      · intro impossible; rw [was_lost] at impossible; cases impossible
      · intro impossible; rw [was_lost] at impossible; cases impossible
      · rw [was_lost]; intro impossible; cases impossible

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
  cases (TcpEffect.resent_effect iR iM eR eM c start text prevMax c').mp h <;>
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
  cases (TcpEffect.resent_effect iR iM eR eM c start text prevMax c').mp h <;>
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
      incarnation.keep_alive_from := self2.incarnation.keep_alive_from,
        incarnation.last_keep_alive := self2.incarnation.last_keep_alive } ∧
    (self2.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∨
     (c.incarnation.keep_alive_owed = conn.KeepAlive.Owed ∧ self2.incarnation.keep_alive_owed = conn.KeepAlive.No)) ∧
    (c.incarnation.idle = .On →
      (((built.plan.seq.val < c.incarnation.send.una.val ∧ built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8) →
        self2.incarnation.keep_alive_owed = .No ∧ self2.incarnation.keep_alive_from = now ∧ 0 < self2.incarnation.probes_unanswered.val) ∧
       (¬ (built.plan.seq.val < c.incarnation.send.una.val ∧ built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8) →
        self2.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧ self2.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
        self2.incarnation.probes_unanswered = c.incarnation.probes_unanswered ∧
        self2.incarnation.last_keep_alive = c.incarnation.last_keep_alive)) ∧
      self2.incarnation.retrans.retry_since = c.incarnation.retrans.retry_since) ∧
    self2.incarnation.last_keep_alive =
      if c.incarnation.idle = .On ∧ (built.plan.seq.val < c.incarnation.send.una.val ∧ built.plan.text = 0#u64 ∧
        (built.plan.flags &&& arrive.FIN) = 0#u8) then now
      else c.incarnation.last_keep_alive := by
  cases idle with
  | false =>
    have hoff : c.incarnation.idle ≠ .On := fun hon => by have := hidle_iff.2 hon; cases this
    simp only [Bool.false_eq_true, ↓reduceIte] at hs2
    obtain rfl := ok_inj hs2
    exact ⟨rfl, Or.inl (by rw [hs1_eq]), fun hon => absurd hon hoff,
      by rw [ite_eq_right (fun h => hoff h.1), hs1_eq]⟩
  | true =>
    have hon : c.incarnation.idle = .On := hidle_iff.1 rfl
    simp only [↓reduceIte, TcpEffect.idle_sent_eq] at hs2
    obtain rfl := ok_inj hs2
    have hpr_pos : 0 < (core.num.U8.saturating_add self1.incarnation.probes_unanswered 1#u8).val := by
      rw [core.num.U8.saturating_add_val_eq]
      simp only [UScalar.max, UScalarTy.numBits]
      have h1 : (1#u8 : U8).val = 1 := rfl
      omega
    refine ⟨rfl, ?_, fun _ => ⟨⟨fun hc => ?_, fun hnc => ?_⟩, ?_⟩, ?_⟩
    · dsimp only
      split
      · cases h1 : c.incarnation.keep_alive_owed
        · exact Or.inl rfl
        · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl (by rw [hs1_eq])
    · have hsn : self1.incarnation.send.una = c.incarnation.send.una := by rw [hs1_eq]
      dsimp only; rw [hsn]; simp [hc, hpr_pos]
    · have hsn : self1.incarnation.send.una = c.incarnation.send.una := by rw [hs1_eq]
      have hka1 : self1.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed := by rw [hs1_eq]
      have hkf1 : self1.incarnation.keep_alive_from = c.incarnation.keep_alive_from := by rw [hs1_eq]
      have hpu1 : self1.incarnation.probes_unanswered = c.incarnation.probes_unanswered := by rw [hs1_eq]
      have hlk1 : self1.incarnation.last_keep_alive = c.incarnation.last_keep_alive := by rw [hs1_eq]
      dsimp only; rw [hsn]; simp [hnc, hka1, hkf1, hpu1, hlk1]
    · change self1.incarnation.retrans.retry_since = c.incarnation.retrans.retry_since
      rw [hs1_eq]
    · have hsn : self1.incarnation.send.una = c.incarnation.send.una := by rw [hs1_eq]
      have hlk1 : self1.incarnation.last_keep_alive = c.incarnation.last_keep_alive := by rw [hs1_eq]
      dsimp only
      rw [hsn, hlk1]
      by_cases hk : built.plan.seq.val < c.incarnation.send.una.val ∧ built.plan.text = 0#u64 ∧
          (built.plan.flags &&& arrive.FIN) = 0#u8
      · simp [hk, hon]
      · simp [hk]

/-- Fields and resend obligations observed at the committed resend stage. -/
structure SentResendFacts {B E : Type} (c out : conn.Conn B E) (plan : output.Plan) where
  row : out = { c with
    incarnation.resend := out.incarnation.resend
    incarnation.congestion := out.incarnation.congestion
    incarnation.send_cold := out.incarnation.send_cold }
  noResend : c.incarnation.resend = .No → out.incarnation.resend = .No
  resend : SendResendFrame c out plan
  cursor : out.incarnation.congestion.recovery = c.incarnation.congestion.recovery ∧
    out.incarnation.send_cold.timer_resent = c.incarnation.send_cold.timer_resent ∧
    out.incarnation.send_cold.iw_sent = c.incarnation.send_cold.iw_sent ∧
    out.incarnation.send_cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
    out.incarnation.send_cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
    out.incarnation.send_cold.prev_loss_end = c.incarnation.send_cold.prev_loss_end
  cold : out.incarnation.send_cold.largest_flight_segment = c.incarnation.send_cold.largest_flight_segment ∧
    out.incarnation.send_cold.limited_sent = c.incarnation.send_cold.limited_sent ∧
    out.incarnation.send_cold.limited_credit = c.incarnation.send_cold.limited_credit ∧
    out.incarnation.congestion.cwnd = c.incarnation.congestion.cwnd
  congestion : ResentCongKeep c out

theorem sent_resent_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {c out : conn.Conn B E} {plan : output.Plan}
    (run : TcpEffect.SentResendRun iR iM eR eM c plan out) :
    SentResendFacts c out plan ∧
      (plan.text = 0#u64 → output.Conn.resend_waits iR iM eR eM c plan = ok true →
        c.incarnation.resend = .First → out.incarnation.resend = .First) := by
  have writes {row : conn.Conn B E} (pending : c.incarnation.resend ≠ .No)
      (sent : output.Conn.resent iR iM eR eM c plan.seq plan.text c.incarnation.send.max = ok row) :
      SentResendFacts c row plan := by
    obtain ⟨frame, resend⟩ := resent_frame iR iM eR eM c row plan pending sent
    exact ⟨frame, fun no => (pending no).elim, resend,
      resent_cursor_fields iR iM eR eM _ _ _ _ _ sent,
      resent_cold_counts iR iM eR eM _ _ _ _ _ sent, resent_cong_keep iR iM eR eM _ _ _ _ _ sent⟩
  cases run with
  | no_resend no =>
    refine ⟨⟨rfl, id, Or.inr ⟨id, ?_, ?_, Or.inl ⟨rfl, Or.inr (Or.inr no)⟩⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, fun _ _ first => first⟩
    · intro first; rw [no] at first; cases first
    · intro lost; rw [no] at lost; cases lost
  | resent_text pending positive sent =>
    refine ⟨writes pending sent, fun empty _ _ => ?_⟩
    rw [empty] at positive
    exact (Nat.lt_irrefl 0 positive).elim
  | waits _ noText waits =>
    have empty : plan.text = 0#u64 := by
      apply UScalar.eq_of_val_eq
      have narrowed : ¬ 0 < plan.text.val := noText
      change plan.text.val = 0
      omega
    obtain ⟨ackOwed, ackFlags⟩ := resend_waits_ack iR iM eR eM c plan waits
    exact ⟨⟨rfl, id, Or.inl ⟨rfl, rfl, ackOwed, ackFlags, empty⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, fun _ _ first => first⟩
  | resent_empty pending _ noWait sent =>
    exact ⟨writes pending sent, fun _ waits _ => by
      have impossible : false = true := Library.ok_inj (noWait.symm.trans waits)
      cases impossible⟩

/-- `Conn::sent` keeps `opened`, leaves `retransmissions` zeroed or `resendLimits` unchanged,
and keeps `halfOpenPassive` unchanged when no FIN is sent on a half-open SYN-RECEIVED row. -/
theorem sent_halfOpen_retrans {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c1 : conn.Conn B E) (built : output.Built) (now : U64)
    (h : output.Conn.sent iR iM eR eM c built now = ok c1)
    (hno_fin : c.incarnation.state = .SynReceived → c.incarnation.send.fin = .None →
      (built.plan.flags &&& arrive.FIN) = 0#u8) :
    TcpEffect.halfOpenPassive c1 = TcpEffect.halfOpenPassive c ∧
    (c1.incarnation.retrans.retransmissions = 0#u8 ∨
      TcpEffect.resendLimits c1.incarnation.retrans = TcpEffect.resendLimits c.incarnation.retrans) := by
  cases (TcpEffect.sent_effect iR iM eR eM c built now c1).mp h with
  | mk repair_run resend_run idle_run end_run karn_run _ ack_run retrans_run cold_run tail_run =>
    have h1 : ∀ {a b : conn.Conn B E}, TcpEffect.SentResendRun iR iM eR eM a built.plan b →
        b.incarnation.state = a.incarnation.state ∧ b.incarnation.opened = a.incarnation.opened ∧
        b.incarnation.send.fin = a.incarnation.send.fin ∧
        TcpEffect.resendLimits b.incarnation.retrans = TcpEffect.resendLimits a.incarnation.retrans := by
      intro a b hr
      cases hr with
      | no_resend _ | waits _ _ _ => exact ⟨rfl, rfl, rfl, rfl⟩
      | resent_text _ _ hres | resent_empty _ _ _ hres =>
        cases (TcpEffect.resent_effect iR iM eR eM a _ _ _ b).mp hres <;> exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨s1_st, s1_op, s1_fin, s1_rt⟩ := h1 resend_run
    have h2 : ∀ {a b : conn.Conn B E} {id : Bool}, TcpEffect.SentIdleRun iR iM eR eM a built.plan now id b →
        b.incarnation.state = a.incarnation.state ∧ b.incarnation.opened = a.incarnation.opened ∧
        b.incarnation.send.fin = a.incarnation.send.fin ∧
        TcpEffect.resendLimits b.incarnation.retrans = TcpEffect.resendLimits a.incarnation.retrans := by
      intro a b id hr
      cases hr with
      | off _ => exact ⟨rfl, rfl, rfl, rfl⟩
      | on _ his =>
        rw [TcpEffect.idle_sent_eq] at his
        obtain rfl := ok_inj his
        exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨s2_st, s2_op, s2_fin, s2_rt⟩ := h2 idle_run
    have h3_op_rt : ∀ {a b : conn.Conn B E} {d e : U64} {rf again : Bool},
        TcpEffect.SentEndRun iR iM eR eM a built.plan built.header rf again b d e →
        a.incarnation.state = c.incarnation.state → a.incarnation.send.fin = c.incarnation.send.fin →
        b.incarnation.opened = a.incarnation.opened ∧
        TcpEffect.resendLimits b.incarnation.retrans = TcpEffect.resendLimits a.incarnation.retrans ∧
        (a.incarnation.state = .SynReceived → a.incarnation.send.fin = .None →
          b.incarnation.state = .SynReceived ∧ b.incarnation.send.fin = .None) ∧
        (b.incarnation.state = .SynReceived → b.incarnation.send.fin = .None →
          a.incarnation.state = .SynReceived ∧ a.incarnation.send.fin = .None) := by
      intro a b d e rf again hr hast hafin
      cases hr with
      | plain _ _ => exact ⟨rfl, rfl, fun hs hf => ⟨hs, hf⟩, fun hs hf => ⟨hs, hf⟩⟩
      | syn_only _ _ _ _ _ => exact ⟨rfl, rfl, fun hs hf => ⟨hs, hf⟩, fun hs hf => ⟨hs, hf⟩⟩
      | with_fin _ has_fin _ _ _ after_fin _ _ =>
        have hfin_ne : (built.plan.flags &&& arrive.FIN) ≠ 0#u8 := by
          intro hz
          apply has_fin
          unfold TcpEffect.sentHasFin TcpEffect.sentSynFin
          have hband : ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) = 0#u8 := by
            have hv : (built.plan.flags.val &&& arrive.FIN.val) = 0 := congrArg UScalar.val hz
            apply UScalar.eq_of_val_eq
            change ((built.plan.flags.val &&& (arrive.SYN.val ||| arrive.FIN.val)) &&& arrive.FIN.val) = 0
            rw [arrive.FIN_val] at hv
            rw [arrive.SYN_val, arrive.FIN_val]
            rw [show (2 ||| 1) = 3 by decide, Nat.and_assoc, show (3 &&& 1) = 1 by decide]
            exact hv
          simp [hband]; decide
        have hfa := (after_fin_sent_fields iR iM eR eM _ b after_fin).1
        refine ⟨by rw [hfa], by rw [hfa], ?_, ?_⟩
        · intro hs hf
          exact absurd (hno_fin (hast.symm.trans hs) (hafin.symm.trans hf)) hfin_ne
        · intro _ hbf
          rw [hfa] at hbf; cases hbf
    obtain ⟨s3_op, s3_rt, s3_fwd, s3_bwd⟩ := h3_op_rt end_run (s2_st.trans s1_st) (s2_fin.trans s1_fin)
    have h4 : ∀ {a b : conn.Conn B E} {es pm : U64}, TcpEffect.SentKarnRun iR iM eR eM a built.plan es pm now b →
        b.incarnation.state = a.incarnation.state ∧ b.incarnation.opened = a.incarnation.opened ∧
        b.incarnation.send.fin = a.incarnation.send.fin ∧
        TcpEffect.resendLimits b.incarnation.retrans = TcpEffect.resendLimits a.incarnation.retrans := by
      intro a b es pm hr
      cases hr with
      | skip _ => exact ⟨rfl, rfl, rfl, rfl⟩
      | karn _ hk => rw [sent_karn_fields iR iM eR eM a b _ _ _ _ hk]; exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨s4_st, s4_op, s4_fin, s4_rt⟩ := h4 karn_run
    have h5 : ∀ {a b : conn.Conn B E} {es pm : U64} {f1 : flight.Flight E} {id tc : Bool},
        TcpEffect.SentAckRun iR iM eR eM a built.plan built.window es pm f1 id b tc →
        b.incarnation.state = a.incarnation.state ∧ b.incarnation.opened = a.incarnation.opened ∧
        b.incarnation.send.fin = a.incarnation.send.fin ∧
        TcpEffect.resendLimits b.incarnation.retrans = TcpEffect.resendLimits a.incarnation.retrans := by
      intro a b es pm f1 id tc hr
      cases hr with
      | no_ack _ => exact ⟨rfl, rfl, rfl, rfl⟩
      | ack_syn _ _ hoff =>
        cases TcpEffect.offered_syn_to_run iR iM eR eM hoff; exact ⟨rfl, rfl, rfl, rfl⟩
      | ack _ _ hoff =>
        cases TcpEffect.offered_to_run iR iM eR eM hoff; exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨s5_st, s5_op, s5_fin, s5_rt⟩ := h5 ack_run
    have harm_fields : ∀ (x y z : conn.Conn B E) (es rto : U64) (tm : Bool),
        (TcpEffect.sentArmRow x y z built.plan es now rto tm).incarnation.state = z.incarnation.state ∧
        (TcpEffect.sentArmRow x y z built.plan es now rto tm).incarnation.opened = z.incarnation.opened ∧
        (TcpEffect.sentArmRow x y z built.plan es now rto tm).incarnation.send.fin = z.incarnation.send.fin ∧
        ((TcpEffect.sentArmRow x y z built.plan es now rto tm).incarnation.retrans.retransmissions = 0#u8 ∨
         TcpEffect.resendLimits (TcpEffect.sentArmRow x y z built.plan es now rto tm).incarnation.retrans = TcpEffect.resendLimits z.incarnation.retrans) := by
      intro x y z es rto tm
      refine ⟨rfl, rfl, rfl, ?_⟩
      unfold TcpEffect.sentArmRow TcpEffect.sentArmFields
      dsimp only
      split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl
    have h6 : ∀ {a b : conn.Conn B E} {es : U64} {tc1 tc2 : Bool},
        TcpEffect.SentRetransRun iR iM eR eM c a built.plan es now tc1 b tc2 →
        b.incarnation.state = a.incarnation.state ∧ b.incarnation.opened = a.incarnation.opened ∧
        b.incarnation.send.fin = a.incarnation.send.fin ∧
        (b.incarnation.retrans.retransmissions = 0#u8 ∨
          TcpEffect.resendLimits b.incarnation.retrans = TcpEffect.resendLimits a.incarnation.retrans) := by
      intro a b es tc1 tc2 hr
      cases hr with
      | skip _ => exact ⟨rfl, rfl, rfl, Or.inr rfl⟩
      | empty _ _ _ => exact harm_fields c a a es _ tc1
      | text_hot _ _ _ _ => exact harm_fields c a _ es _ _
      | text_cold _ _ _ _ hcold =>
        have hcf := (sent_cold_fields iR iM eR eM _ _ _ _ _ _ hcold).1
        have hcr := TcpLayerTopTimersEmitSent.sent_cold_resend_limits iR iM eR eM _ _ _ _ _ _ hcold
        obtain ⟨a1, a2, a3, a4⟩ := harm_fields c a _ es _ _
        refine ⟨by rw [a1, hcf],
          by rw [a2, hcf],
          by rw [a3, hcf], ?_⟩
        rcases a4 with h0 | hs
        · exact Or.inl h0
        · exact Or.inr (hs.trans hcr)
    obtain ⟨s6_st, s6_op, s6_fin, s6_rt⟩ := h6 retrans_run
    have h7 : ∀ {a b : conn.Conn B E} {pm es : U64},
        TcpEffect.SentSynFinColdRun iR iM eR eM a built.plan pm es now b →
        b.incarnation.state = a.incarnation.state ∧ b.incarnation.opened = a.incarnation.opened ∧
        b.incarnation.send.fin = a.incarnation.send.fin ∧
        TcpEffect.resendLimits b.incarnation.retrans = TcpEffect.resendLimits a.incarnation.retrans := by
      intro a b pm es hr
      cases hr with
      | skip _ => exact ⟨rfl, rfl, rfl, rfl⟩
      | cold _ _ _ hcold =>
        have hcf := (sent_cold_fields iR iM eR eM a b _ _ _ _ hcold).1
        have hcr := TcpLayerTopTimersEmitSent.sent_cold_resend_limits iR iM eR eM a b _ _ _ _ hcold
        exact ⟨by rw [hcf], by rw [hcf], by rw [hcf], hcr⟩
    obtain ⟨s7_st, s7_op, s7_fin, s7_rt⟩ := h7 cold_run
    have h8 : ∀ {a b : conn.Conn B E} {id tc2 : Bool},
        TcpEffect.SentTailRun iR iM eR eM a now id tc2 b →
        b.incarnation.state = a.incarnation.state ∧ b.incarnation.opened = a.incarnation.opened ∧
        b.incarnation.send.fin = a.incarnation.send.fin ∧
        TcpEffect.resendLimits b.incarnation.retrans = TcpEffect.resendLimits a.incarnation.retrans := by
      intro a b id tc2 hr
      cases hr with
      | mk _ _ arm_run settle_run mt_run =>
        have ha : ∀ {x y : conn.Conn B E}, TcpEffect.SentIdleArmRun iR iM eR eM x id y →
            y.incarnation.state = x.incarnation.state ∧ y.incarnation.opened = x.incarnation.opened ∧
            y.incarnation.send.fin = x.incarnation.send.fin ∧
            TcpEffect.resendLimits y.incarnation.retrans = TcpEffect.resendLimits x.incarnation.retrans := by
          intro x y h'
          cases h' with
          | off _ => exact ⟨rfl, rfl, rfl, rfl⟩
          | on _ harm => rw [TcpEffect.arm_idle_eq] at harm; obtain rfl := ok_inj harm; exact ⟨rfl, rfl, rfl, rfl⟩
        obtain ⟨a1, a2, a3, a4⟩ := ha arm_run
        have hs : ∀ {x y : conn.Conn B E} {tc3 : Bool}, TcpEffect.SentSettleRun x tc3 y →
            y.incarnation.state = x.incarnation.state ∧ y.incarnation.opened = x.incarnation.opened ∧
            y.incarnation.send.fin = x.incarnation.send.fin ∧
            TcpEffect.resendLimits y.incarnation.retrans = TcpEffect.resendLimits x.incarnation.retrans := by
          intro x y tc3 h'
          cases h' <;> exact ⟨rfl, rfl, rfl, rfl⟩
        obtain ⟨b1, b2, b3, b4⟩ := hs settle_run
        have hf_all : ∀ (x : conn.Conn B E) (m : Bool),
            (TcpEffect.sentFinalRow x m).incarnation.state = x.incarnation.state ∧
            (TcpEffect.sentFinalRow x m).incarnation.opened = x.incarnation.opened ∧
            (TcpEffect.sentFinalRow x m).incarnation.send.fin = x.incarnation.send.fin ∧
            TcpEffect.resendLimits (TcpEffect.sentFinalRow x m).incarnation.retrans = TcpEffect.resendLimits x.incarnation.retrans := by
          intro x m; unfold TcpEffect.sentFinalRow; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
        obtain ⟨hf_st, hf_op, hf_fin, hf_rt⟩ := hf_all _ _
        exact ⟨hf_st.trans (b1.trans a1), hf_op.trans (b2.trans a2),
          hf_fin.trans (b3.trans a3), hf_rt.trans (b4.trans a4)⟩
    obtain ⟨s8_st, s8_op, s8_fin, s8_rt⟩ := h8 tail_run
    have hop : c1.incarnation.opened = c.incarnation.opened :=
      s8_op.trans (s7_op.trans (s6_op.trans (s5_op.trans (s4_op.trans (s3_op.trans (s2_op.trans s1_op))))))
    refine ⟨?_, ?_⟩
    · apply Bool.eq_iff_iff.mpr
      rw [TcpEffect.halfOpenPassive_iff, TcpEffect.halfOpenPassive_iff]
      simp only [TcpLayerReturnsToListen.returnsToListen, TcpLayerReturnsToListen.openedPassive,
        TcpLayerReturnsToListen.noFin, Bool.and_eq_true]
      constructor
      · intro hho
        obtain ⟨hs, ho_b, hf_b⟩ := hho
        have hf : c1.incarnation.send.fin = .None := by
          cases hcf : c1.incarnation.send.fin <;> simp [hcf] at hf_b ⊢
        have hs3 : _ = conn.State.SynReceived := (s8_st.trans (s7_st.trans (s6_st.trans (s5_st.trans s4_st)))).symm.trans hs
        have hf3 : _ = conn.Fin.None := (s8_fin.trans (s7_fin.trans (s6_fin.trans (s5_fin.trans s4_fin)))).symm.trans hf
        obtain ⟨hs2, hf2⟩ := s3_bwd hs3 hf3
        have hcf0 : c.incarnation.send.fin = .None := (s2_fin.trans s1_fin).symm.trans hf2
        exact ⟨(s2_st.trans s1_st).symm.trans hs2, by rw [← hop]; exact ho_b, by rw [hcf0]⟩
      · intro hho
        obtain ⟨hs, ho_b, hf_b⟩ := hho
        have hf : c.incarnation.send.fin = .None := by
          cases hcf : c.incarnation.send.fin <;> simp [hcf] at hf_b ⊢
        obtain ⟨hs3, hf3⟩ := s3_fwd ((s2_st.trans s1_st).trans hs) ((s2_fin.trans s1_fin).trans hf)
        have hcf1 : c1.incarnation.send.fin = .None := (s8_fin.trans (s7_fin.trans (s6_fin.trans (s5_fin.trans s4_fin)))).trans hf3
        exact ⟨(s8_st.trans (s7_st.trans (s6_st.trans (s5_st.trans s4_st)))).trans hs3,
          by rw [hop]; exact ho_b, by rw [hcf1]⟩
    · rcases s6_rt with h0 | hs
      · exact Or.inl ((congrArg Prod.fst (s8_rt.trans s7_rt)).trans h0)
      · exact Or.inr (s8_rt.trans (s7_rt.trans (hs.trans (s5_rt.trans (s4_rt.trans (s3_rt.trans (s2_rt.trans s1_rt)))))))

end TcpLayerTopTimersBurstSent
