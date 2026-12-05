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
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Sent.CursorSteps.SentIdleFacts
import TcpLayer.Lemmas.Timers.Burst.Sent.CursorSteps.SentStep6Idle
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Fields
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tup.SentTupCursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tup.SentTupleKept
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Emit.Sent.SentColdRetryFields
import TcpLayer.Effect.Alive.IdleOn

/-! # TcpLayerTopTimersBurstSent: the walk prefix of sent: last send and retry fields -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows
open TcpLayerStepClock
open TcpLayerTopTimersWake (far_val)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstSent

open Classical in
theorem sent_walk_prefix_karn {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (h : output.Conn.sent iR iM eR eM c built now = ok c1) {P : Prop}
    (finish : ∀ (self1 self2 self3 self4 self5 : conn.Conn B E)
      (idle tc1 : Bool) (end1 next1 max1 : U64) (tup : SentTup B E)
    (_hs1_eq : self1 =
      { c with incarnation.resend := self1.incarnation.resend, incarnation.congestion := self1.incarnation.congestion, incarnation.send_cold := self1.incarnation.send_cold })
    (_hs2_eq : self2 = { self1 with
        incarnation.keep_alive_owed := self2.incarnation.keep_alive_owed, incarnation.probes_unanswered := self2.incarnation.probes_unanswered,
        incarnation.keep_alive_from := self2.incarnation.keep_alive_from, incarnation.outstanding_since := self2.incarnation.outstanding_since,
        incarnation.last_keep_alive := self2.incarnation.last_keep_alive })
    (_hs3_eq : self3 = { self2 with
        incarnation.state := self3.incarnation.state, reopen := self3.reopen, incarnation.send := { self2.incarnation.send with fin := self3.incarnation.send.fin } })
    (_hs4_eq : self4 = { self3 with incarnation.karn := self4.incarnation.karn })
    (_hs5_eq : self5 = { self4 with
        incarnation.ack_owed := self5.incarnation.ack_owed, incarnation.last_ack_sent := self5.incarnation.last_ack_sent,
        incarnation.timers := { self4.incarnation.timers with ack := self5.incarnation.timers.ack },
        incarnation.send := { self4.incarnation.send with next := next1, max := max1 }, incarnation.recv := self5.incarnation.recv,
        incarnation.send_cold := { self4.incarnation.send_cold with
          first_syn_ack := self5.incarnation.send_cold.first_syn_ack } })
    (_hs1_keeps :
      (c.incarnation.resend = .No → self1.incarnation.resend = .No) ∧
      (built.plan.text = 0#u64 → output.Conn.resend_waits iR iM eR eM c built.plan = ok true →
        c.incarnation.resend = .First → self1.incarnation.resend = .First))
    (_hs1_resend : SendResendFrame c self1 built.plan)
    (_hs1_cur : self1.incarnation.congestion.recovery = c.incarnation.congestion.recovery ∧
      self1.incarnation.send_cold.timer_resent_end = c.incarnation.send_cold.timer_resent_end ∧
      self1.incarnation.send_cold.iw_sent = c.incarnation.send_cold.iw_sent ∧
      self1.incarnation.send_cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      self1.incarnation.send_cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
      self1.incarnation.send_cold.prev_loss_end = c.incarnation.send_cold.prev_loss_end)
    (_hidle_iff : idle = true ↔ c.incarnation.idle = .On)
    (_hs2_ka : self2.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∨
      (c.incarnation.keep_alive_owed = .Owed ∧ self2.incarnation.keep_alive_owed = .No))
    (_hs2_idle : c.incarnation.idle = .On →
      (((built.plan.seq.val < c.incarnation.send.next.val ∧ built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8) →
        self2.incarnation.keep_alive_owed = .No ∧ self2.incarnation.keep_alive_from = now ∧ 0 < self2.incarnation.probes_unanswered.val) ∧
       (¬ (built.plan.seq.val < c.incarnation.send.next.val ∧ built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8) →
        self2.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧ self2.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
        self2.incarnation.probes_unanswered = c.incarnation.probes_unanswered ∧
        self2.incarnation.last_keep_alive = c.incarnation.last_keep_alive)) ∧
      (((0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) ∧ c.incarnation.send.max = c.incarnation.send.una) →
        self2.incarnation.outstanding_since = now) ∧
      (¬ ((0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) ∧ c.incarnation.send.max = c.incarnation.send.una) →
        self2.incarnation.outstanding_since = c.incarnation.outstanding_since))
    (_hs2_lka : self2.incarnation.last_keep_alive =
      if c.incarnation.idle = .On ∧ (built.plan.seq.val < c.incarnation.send.next.val ∧ built.plan.text = 0#u64 ∧
        (built.plan.flags &&& arrive.FIN) = 0#u8) then now
      else c.incarnation.last_keep_alive)
    (_hs3_st : self3.incarnation.state = c.incarnation.state ∨
      (c.incarnation.state = .SynReceived ∧ self3.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .Established ∧ self3.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .CloseWait ∧ self3.incarnation.state = .LastAck))
    (_hs3_reopen : self3.reopen = c.reopen ∨
      (c.reopen.from_tw = true ∧ self3.reopen.from_tw = false))
    (_hs3_established : self3.incarnation.state = .Established →
      c.incarnation.state = .Established ∧ self3.incarnation.send.fin = c.incarnation.send.fin)
    (_hs3_fin : (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      c.incarnation.state = .SynReceived → self3.incarnation.state = .FinWait1)
    (_hend1_v : end1.val = built.plan.seq.val + built.plan.text.val +
      (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8 then 1 else 0) +
      (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8 then 1 else 0))
    (_hend1_ne : end1 ≠ built.plan.seq ↔
      0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (_hnext1_v : next1.val = if end1 = built.plan.seq then c.incarnation.send.next.val
      else max end1.val c.incarnation.send.next.val)
    (_hmax1_v : max1.val = max end1.val c.incarnation.send.max.val)
    (_hs5_ack_t : (built.plan.flags &&& arrive.ACK) ≠ 0#u8 →
      self5.incarnation.ack_owed = false ∧ self5.incarnation.timers.ack = seq.FAR)
    (_hs5_ack_f : (built.plan.flags &&& arrive.ACK) = 0#u8 →
      self5.incarnation.ack_owed = c.incarnation.ack_owed ∧ self5.incarnation.timers.ack = c.incarnation.timers.ack ∧
        self5.incarnation.recv = c.incarnation.recv)
    (_tupleRun : sentTupStep iR iM eR eM self5 built.plan end1 c.incarnation.send.max now tc1 = ok tup)
    (_remainder : sentAfterTuple iR iM eR eM (tupToConn tup) built.plan
      (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) c.incarnation.send.max end1 now idle
      (sentTupChanged tup) = ok c1)
    (_hs1_cold : self1.incarnation.send_cold.largest_flight_segment =
        c.incarnation.send_cold.largest_flight_segment ∧
      self1.incarnation.send_cold.limited_sent = c.incarnation.send_cold.limited_sent ∧
      self1.incarnation.send_cold.limited_credit = c.incarnation.send_cold.limited_credit ∧
      self1.incarnation.congestion.cwnd = c.incarnation.congestion.cwnd)
    (_hs4_karn : self4.incarnation.karn =
      if end1 ≠ built.plan.seq ∧ c.incarnation.agreed.stamps = .Off then
        if built.plan.seq.val < c.incarnation.send.max.val then
          { c.incarnation.karn with active := false }
        else if c.incarnation.karn.active = false then
          { seq := end1, sent_at := now, active := true }
        else c.incarnation.karn
      else c.incarnation.karn)
    (_hs1_cong : ResentCongKeep c self1), P) : P := by
  unfold output.Conn.sent at h
  -- Step 1: `resent`
  obtain ⟨⟨r0, b0⟩, hrb0, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hr0_eq : r0 = c.incarnation.resend := by
    cases hr : c.incarnation.resend <;> rw [hr] at hrb0 <;> exact (Prod.mk.inj (ok_inj hrb0)).1.symm
  have hb0_iff : b0 = true ↔ c.incarnation.resend = conn.Resend.No := by
    cases hr : c.incarnation.resend <;> rw [hr] at hrb0 <;> have := (Prod.mk.inj (ok_inj hrb0)).2 <;> simp [← this]
  obtain ⟨⟨self1, plan⟩, hs1, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hs1_cold := sent_resent_cold iR iM eR eM c self1 built plan r0 b0 hr0_eq hs1
  have hs1_cong := sent_resent_cong iR iM eR eM c self1 built plan r0 b0 hr0_eq hs1
  obtain ⟨rfl, hs1_eq, hs1_keeps, hs1_resend, hs1_cur⟩ :=
    sent_resent_facts iR iM eR eM c self1 built plan r0 b0 hr0_eq hb0_iff hs1
  -- Step 2: `idle_on` + `idle_sent`
  simp only [lift, bind_ok] at h
  obtain ⟨idle, hidle_on, h⟩ := bind_ok_inv h
  have hidle_iff : idle = true ↔ c.incarnation.idle = conn.Idle.On := by
    simp only [TcpLayerIdleOn.idle_on_eq, TcpLayerIdleOn.idleOn] at hidle_on
    rw [hs1_eq] at hidle_on
    cases hi : c.incarnation.idle <;> rw [hi] at hidle_on <;> obtain rfl := ok_inj hidle_on <;> simp
  obtain ⟨self2, hs2, h⟩ := bind_ok_inv h
  set syn_fin := built.plan.flags &&& (arrive.SYN ||| arrive.FIN)
  have hs2_facts := sent_idle_facts iR iM eR eM c self1 self2 built now idle hs1_eq hidle_iff hs2
  obtain ⟨hs2_eq, hs2_ka, hs2_idle, hs2_lka⟩ := hs2_facts
  -- Step 3: `end` + `after_fin_sent`
  obtain ⟨⟨self3, end1⟩, hs3, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hs3_facts := sent_end_facts iR iM eR eM c self1 self2 self3 built end1 hs1_eq hs2_eq hs3
  obtain ⟨hs3_eq, hs3_st, hs3_reopen, hend1_v, hend1_ne, hs3_established, hs3_fin⟩ := hs3_facts
  -- Step 4: `sent_karn`
  obtain ⟨⟨st_s, st_b⟩, hst_s, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hst_eq : st_s = self3.incarnation.agreed.stamps := by
    cases hs : self3.incarnation.agreed.stamps <;> rw [hs] at hst_s <;> exact (Prod.mk.inj (ok_inj hst_s)).1.symm
  obtain ⟨self4, hs4, h⟩ := bind_ok_inv h
  have hs4_eq : self4 = { self3 with incarnation.karn := self4.incarnation.karn } := by
    have ha_id : { self3 with incarnation.agreed := { self3.incarnation.agreed with stamps := st_s } } = self3 := by rw [hst_eq]
    split at hs4
    · rw [ha_id] at hs4; exact sent_karn_fields iR iM eR eM self3 self4 _ _ _ _ hs4
    · rw [ha_id] at hs4; obtain rfl := ok_inj hs4; rfl
  have hs4_karn : self4.incarnation.karn =
      if end1 ≠ built.plan.seq ∧ c.incarnation.agreed.stamps = .Off then
        if built.plan.seq.val < c.incarnation.send.max.val then
          { c.incarnation.karn with active := false }
        else if c.incarnation.karn.active = false then
          { seq := end1, sent_at := now, active := true }
        else c.incarnation.karn
      else c.incarnation.karn := by
    have hk3 : self3.incarnation.karn = c.incarnation.karn := by rw [hs3_eq, hs2_eq, hs1_eq]
    have hst3 : self3.incarnation.agreed.stamps = c.incarnation.agreed.stamps := by
      rw [hs3_eq, hs2_eq, hs1_eq]
    have ha_id : { self3 with incarnation.agreed := { self3.incarnation.agreed with stamps := st_s } } = self3 := by rw [hst_eq]
    have hb1 : st_b = true ↔ c.incarnation.agreed.stamps = .Off := by
      rw [← hst3]
      cases hs : self3.incarnation.agreed.stamps <;> rw [hs] at hst_s <;>
        have := (Prod.mk.inj (ok_inj hst_s)).2 <;> simp [← this]
    split at hs4
    · rename_i hcond
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
      have hcond' : end1 ≠ built.plan.seq ∧ c.incarnation.agreed.stamps = .Off :=
        ⟨hcond.1, hb1.mp hcond.2⟩
      rw [ha_id, TcpLayerTopTimersEmitSent.sent_karn_spec] at hs4
      obtain rfl := ok_inj hs4
      simp only [hcond', ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      by_cases hlt : built.plan.seq.val < c.incarnation.send.max.val
      · simp only [hlt, ↓reduceIte, hk3]
      · simp only [hlt, ↓reduceIte]
        by_cases ha : c.incarnation.karn.active = false
        · simp only [hk3, hst3, ha, hcond'.2, and_self, ↓reduceIte]
        · simp only [hk3, hst3, ha, Bool.not_eq_false, Bool.true_eq_false, false_and, ↓reduceIte]
    · rename_i hcond
      rw [ha_id] at hs4
      obtain rfl := ok_inj hs4
      have hn : ¬ (end1 ≠ built.plan.seq ∧ c.incarnation.agreed.stamps = .Off) := by
        rintro ⟨h1, h2⟩
        apply hcond
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
        exact ⟨h1, hb1.mpr h2⟩
      simp only [hn, ↓reduceIte, hk3]
  -- Step 5: `next` / `max` + `ACK` / `offer_window` / `offered`
  obtain ⟨next1, hnext1, h⟩ := bind_ok_inv h
  obtain ⟨max1, hmax1, h⟩ := bind_ok_inv h
  have hnext1_v : next1.val =
      if end1 = built.plan.seq then c.incarnation.send.next.val else max end1.val c.incarnation.send.next.val := by
    have hsn : self4.incarnation.send.next = c.incarnation.send.next := by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]
    rw [hsn] at hnext1
    split at hnext1
    · rename_i advances
      obtain rfl := ok_inj hnext1
      obtain ⟨used, ahead⟩ := (Bool.and_eq_true _ _).mp advances
      rw [ite_eq_right (bne_iff_ne.mp used)]
      have : c.incarnation.send.next.val < end1.val := of_decide_eq_true ahead
      exact (Nat.max_eq_left (Nat.le_of_lt this)).symm
    · rename_i stopped
      obtain rfl := ok_inj hnext1
      by_cases empty : end1 = built.plan.seq
      · rw [ite_eq_left empty]
      · rw [ite_eq_right empty]
        have ahead : ¬ c.incarnation.send.next < end1 := by
          intro greater
          apply stopped
          exact (Bool.and_eq_true _ _).mpr ⟨bne_iff_ne.mpr empty, decide_eq_true greater⟩
        exact (Nat.max_eq_right (Nat.le_of_not_gt ahead)).symm
  have hmax1_v : max1.val = max end1.val c.incarnation.send.max.val := by
    have hsm : self4.incarnation.send.max = c.incarnation.send.max := by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]
    rw [hsm] at hmax1
    split at hmax1
    · rename_i hgt; obtain rfl := ok_inj hmax1; have : c.incarnation.send.max.val < end1.val := hgt; omega
    · rename_i hle; obtain rfl := ok_inj hmax1; have : ¬ c.incarnation.send.max.val < end1.val := hle; omega
  obtain ⟨⟨self5, tc1⟩, hs5, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hs5_facts : self5 = { self4 with
        incarnation.ack_owed := self5.incarnation.ack_owed, incarnation.last_ack_sent := self5.incarnation.last_ack_sent,
        incarnation.timers := { self4.incarnation.timers with ack := self5.incarnation.timers.ack },
        incarnation.send := { self4.incarnation.send with next := next1, max := max1 },
        incarnation.recv := self5.incarnation.recv, incarnation.send_cold := { self4.incarnation.send_cold with
          first_syn_ack := self5.incarnation.send_cold.first_syn_ack } } ∧
      ((built.plan.flags &&& arrive.ACK) ≠ 0#u8 → self5.incarnation.ack_owed = false ∧ self5.incarnation.timers.ack = seq.FAR) ∧
      ((built.plan.flags &&& arrive.ACK) = 0#u8 → self5.incarnation.ack_owed = c.incarnation.ack_owed ∧ self5.incarnation.timers.ack = c.incarnation.timers.ack ∧
        self5.incarnation.recv = c.incarnation.recv) := by
    by_cases hack : (built.plan.flags &&& arrive.ACK) != 0#u8
    · have hack_ne : (built.plan.flags &&& arrive.ACK) ≠ 0#u8 := by simpa [bne_iff_ne] using hack
      simp only [hack, ↓reduceIte] at hs5
      obtain ⟨⟨i4, _⟩, hi4, hs5⟩ := bind_ok_inv hs5; simp only [uncurry_apply_pair] at hs5
      have hi4_far : i4 = seq.FAR := by
        split at hi4
        · exact (Prod.mk.inj (ok_inj hi4)).1.symm
        · rename_i hnf
          have hfeq : self4.incarnation.timers.ack = seq.FAR := by
            by_contra hne; apply hnf; simpa [bne_iff_ne] using hne
          rw [(Prod.mk.inj (ok_inj hi4)).1.symm, hfeq]
      obtain ⟨c_ack, hc_ack, hs5⟩ := bind_ok_inv hs5
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs5)
      have hc_ack_eq : c_ack = { self4 with
          incarnation.ack_owed := false, incarnation.last_ack_sent := self4.incarnation.recv.next,
          incarnation.timers := { self4.incarnation.timers with ack := seq.FAR },
          incarnation.send := { self4.incarnation.send with next := next1, max := max1 },
          incarnation.recv := c_ack.recv,
          incarnation.send_cold := { self4.incarnation.send_cold with
            first_syn_ack := c_ack.send_cold.first_syn_ack } } := by
        split at hc_ack
        · have hf := offered_syn_fields iR iM eR eM _ c_ack _ hc_ack
          rw [hf, hi4_far]
        · have hf := offered_fields iR iM eR eM _ c_ack _ hc_ack
          rw [hf, hi4_far]
      refine ⟨by rw [hc_ack_eq], fun _ => ⟨by rw [hc_ack_eq], by rw [hc_ack_eq]⟩,
        fun h0 => absurd h0 hack_ne⟩
    · have hack_0 : (built.plan.flags &&& arrive.ACK) = 0#u8 := by
        by_contra hne; exact hack (bne_iff_ne.mpr hne)
      simp only [hack, ↓reduceIte] at hs5
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs5)
      exact ⟨by cases self4; rfl, fun hne => absurd hack_0 hne,
        fun _ => ⟨by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq], by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq],
          by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]⟩⟩
  obtain ⟨hs5_eq, hs5_ack_t, hs5_ack_f⟩ := hs5_facts
  -- Step 6: big tuple block (`plan.text > 0` / `retransmit` arming) via standalone `sent_tup_facts`!
  obtain ⟨tup, htup, h⟩ := bind_ok_inv h
  have tupleRun : sentTupStep iR iM eR eM self5 built.plan end1 c.incarnation.send.max now tc1 = ok tup := by as_aux_lemma =>
    unfold sentTupStep
    simp only [lift, bind_ok]
    exact htup
  have remainder : sentAfterTuple iR iM eR eM (tupToConn tup) built.plan syn_fin
      c.incarnation.send.max end1 now idle (sentTupChanged tup) = ok c1 := by as_aux_lemma =>
    rcases tup with ⟨state, ackOwed, idleMode, resend, keepAliveOwed, tsRecent, coldMask, hasRxAckWindow,
    lastRxAckWindow, lastAckSent, lastSend, ends, txBaseSum, txMaxLen, agreed,
    retransmit, persist, timeWait, ack, idleTimer, wake, send,
    recv, congestion, rtt, minRtt, rttConfig, opened, isn, probesUnanswered, probeAnswered, twAtFar,
    lastHeard, keepAliveFrom, lastKeepAlive, outstandingSince, keepAliveAt, userTimeoutAt, softError,
    retrans, karn, challenge, ecn, sendCold, recvCold, cc, isnChosenAt, recoveryExit, settings,
    owes, changed, rowNow, bound, reset, generation, reports, reopen, sacked, sendBuffer,
    recvBuffer, early, changedTimer⟩
    unfold sentAfterTuple sentTupChanged
    simp only [uncurry_apply_pair] at h
    exact h
  exact finish self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tup
    hs1_eq hs2_eq hs3_eq hs4_eq hs5_eq hs1_keeps hs1_resend hs1_cur hidle_iff hs2_ka hs2_idle hs2_lka
    hs3_st hs3_reopen hs3_established hs3_fin hend1_v hend1_ne hnext1_v hmax1_v hs5_ack_t hs5_ack_f tupleRun remainder
    hs1_cold hs4_karn hs1_cong

open Classical in
theorem sent_walk_prefix {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (h : output.Conn.sent iR iM eR eM c built now = ok c1) {P : Prop}
    (finish : ∀ (self1 self2 self3 self4 self5 : conn.Conn B E)
      (idle tc1 : Bool) (end1 next1 max1 : U64) (tup : SentTup B E)
    (_hs1_eq : self1 =
      { c with incarnation.resend := self1.incarnation.resend, incarnation.congestion := self1.incarnation.congestion, incarnation.send_cold := self1.incarnation.send_cold })
    (_hs2_eq : self2 = { self1 with
        incarnation.keep_alive_owed := self2.incarnation.keep_alive_owed, incarnation.probes_unanswered := self2.incarnation.probes_unanswered,
        incarnation.keep_alive_from := self2.incarnation.keep_alive_from, incarnation.outstanding_since := self2.incarnation.outstanding_since,
        incarnation.last_keep_alive := self2.incarnation.last_keep_alive })
    (_hs3_eq : self3 = { self2 with
        incarnation.state := self3.incarnation.state, reopen := self3.reopen, incarnation.send := { self2.incarnation.send with fin := self3.incarnation.send.fin } })
    (_hs4_eq : self4 = { self3 with incarnation.karn := self4.incarnation.karn })
    (_hs5_eq : self5 = { self4 with
        incarnation.ack_owed := self5.incarnation.ack_owed, incarnation.last_ack_sent := self5.incarnation.last_ack_sent,
        incarnation.timers := { self4.incarnation.timers with ack := self5.incarnation.timers.ack },
        incarnation.send := { self4.incarnation.send with next := next1, max := max1 }, incarnation.recv := self5.incarnation.recv,
        incarnation.send_cold := { self4.incarnation.send_cold with
          first_syn_ack := self5.incarnation.send_cold.first_syn_ack } })
    (_hs1_keeps :
      (c.incarnation.resend = .No → self1.incarnation.resend = .No) ∧
      (built.plan.text = 0#u64 → output.Conn.resend_waits iR iM eR eM c built.plan = ok true →
        c.incarnation.resend = .First → self1.incarnation.resend = .First))
    (_hs1_resend : SendResendFrame c self1 built.plan)
    (_hs1_cur : self1.incarnation.congestion.recovery = c.incarnation.congestion.recovery ∧
      self1.incarnation.send_cold.timer_resent_end = c.incarnation.send_cold.timer_resent_end ∧
      self1.incarnation.send_cold.iw_sent = c.incarnation.send_cold.iw_sent ∧
      self1.incarnation.send_cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      self1.incarnation.send_cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
      self1.incarnation.send_cold.prev_loss_end = c.incarnation.send_cold.prev_loss_end)
    (_hidle_iff : idle = true ↔ c.incarnation.idle = .On)
    (_hs2_ka : self2.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∨
      (c.incarnation.keep_alive_owed = .Owed ∧ self2.incarnation.keep_alive_owed = .No))
    (_hs2_idle : c.incarnation.idle = .On →
      (((built.plan.seq.val < c.incarnation.send.next.val ∧ built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8) →
        self2.incarnation.keep_alive_owed = .No ∧ self2.incarnation.keep_alive_from = now ∧ 0 < self2.incarnation.probes_unanswered.val) ∧
       (¬ (built.plan.seq.val < c.incarnation.send.next.val ∧ built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8) →
        self2.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧ self2.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
        self2.incarnation.probes_unanswered = c.incarnation.probes_unanswered ∧
        self2.incarnation.last_keep_alive = c.incarnation.last_keep_alive)) ∧
      (((0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) ∧ c.incarnation.send.max = c.incarnation.send.una) →
        self2.incarnation.outstanding_since = now) ∧
      (¬ ((0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) ∧ c.incarnation.send.max = c.incarnation.send.una) →
        self2.incarnation.outstanding_since = c.incarnation.outstanding_since))
    (_hs2_lka : self2.incarnation.last_keep_alive =
      if c.incarnation.idle = .On ∧ (built.plan.seq.val < c.incarnation.send.next.val ∧ built.plan.text = 0#u64 ∧
        (built.plan.flags &&& arrive.FIN) = 0#u8) then now
      else c.incarnation.last_keep_alive)
    (_hs3_st : self3.incarnation.state = c.incarnation.state ∨
      (c.incarnation.state = .SynReceived ∧ self3.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .Established ∧ self3.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .CloseWait ∧ self3.incarnation.state = .LastAck))
    (_hs3_reopen : self3.reopen = c.reopen ∨
      (c.reopen.from_tw = true ∧ self3.reopen.from_tw = false))
    (_hs3_established : self3.incarnation.state = .Established →
      c.incarnation.state = .Established ∧ self3.incarnation.send.fin = c.incarnation.send.fin)
    (_hs3_fin : (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      c.incarnation.state = .SynReceived → self3.incarnation.state = .FinWait1)
    (_hend1_v : end1.val = built.plan.seq.val + built.plan.text.val +
      (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8 then 1 else 0) +
      (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8 then 1 else 0))
    (_hend1_ne : end1 ≠ built.plan.seq ↔
      0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (_hnext1_v : next1.val = if end1 = built.plan.seq then c.incarnation.send.next.val
      else max end1.val c.incarnation.send.next.val)
    (_hmax1_v : max1.val = max end1.val c.incarnation.send.max.val)
    (_hs5_ack_t : (built.plan.flags &&& arrive.ACK) ≠ 0#u8 →
      self5.incarnation.ack_owed = false ∧ self5.incarnation.timers.ack = seq.FAR)
    (_hs5_ack_f : (built.plan.flags &&& arrive.ACK) = 0#u8 →
      self5.incarnation.ack_owed = c.incarnation.ack_owed ∧ self5.incarnation.timers.ack = c.incarnation.timers.ack ∧
        self5.incarnation.recv = c.incarnation.recv)
    (_tupleRun : sentTupStep iR iM eR eM self5 built.plan end1 c.incarnation.send.max now tc1 = ok tup)
    (_remainder : sentAfterTuple iR iM eR eM (tupToConn tup) built.plan
      (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) c.incarnation.send.max end1 now idle
      (sentTupChanged tup) = ok c1)
    (_hs1_cold : self1.incarnation.send_cold.largest_flight_segment =
        c.incarnation.send_cold.largest_flight_segment ∧
      self1.incarnation.send_cold.limited_sent = c.incarnation.send_cold.limited_sent ∧
      self1.incarnation.send_cold.limited_credit = c.incarnation.send_cold.limited_credit ∧
      self1.incarnation.congestion.cwnd = c.incarnation.congestion.cwnd), P) : P := by
  apply sent_walk_prefix_karn iR iM eR eM now c c1 built h
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tup
    a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 _ _
  exact finish self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tup
    a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25

private theorem sent_tuple_last_send {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (endSeq prevMax now : U64) (timerChanged : Bool)
    (tuple : SentTup B E)
    (run : sentTupStep iR iM eR eM row plan endSeq prevMax now timerChanged = ok tuple) :
    (tupToConn tuple).incarnation.last_send =
      if plan.text > 0#u64 then now else row.incarnation.last_send := by
  unfold sentTupStep at run
  split at run
  · obtain ⟨_, _, run⟩ := bind_ok_inv run
    obtain ⟨selected, read, write⟩ := bind_ok_inv run
    by_cases text : plan.text > 0#u64
    case' pos =>
      rw [ite_eq_left text] at read ⊢
      obtain ⟨_, _, read⟩ := bind_ok_inv read
      simp only [lift, bind_ok] at read
      obtain ⟨_, _, read⟩ := bind_ok_inv read
      obtain ⟨⟨_, _⟩, _, read⟩ := bind_ok_inv read
      simp only [uncurry_apply_pair] at read
      obtain rfl := ok_inj read
    case' neg =>
      rw [ite_eq_right text] at read ⊢
      obtain rfl := ok_inj read
    all_goals
      simp only [uncurry_apply_pair] at write
      obtain ⟨⟨_, _, _, _⟩, _, write⟩ := bind_ok_inv write
      simp only [uncurry_apply_pair] at write
      exact (congrArg (fun fields : SentTup B E =>
        (tupToConn fields).incarnation.last_send) (ok_inj write)).symm
  · rename_i skipped
    obtain rfl := ok_inj run
    have noText : ¬ plan.text > 0#u64 := by
      intro text
      apply skipped
      simp only [text, decide_true, Bool.true_or]
    rw [ite_eq_right noText]
    rfl

private theorem sent_after_tuple_last_send {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (before sent : conn.Conn B E) (plan : output.Plan) (synFin : U8)
    (prevMax endSeq now : U64) (idle timerChanged : Bool)
    (remainder : sentAfterTuple iR iM eR eM before plan synFin prevMax endSeq now idle timerChanged = ok sent) :
    sent.incarnation.last_send = before.incarnation.last_send := by
  unfold sentAfterTuple at remainder
  obtain ⟨cold, coldRun, tail⟩ := bind_ok_inv remainder
  have coldClock : cold.incarnation.last_send = before.incarnation.last_send := by
    split at coldRun
    · split at coldRun
      · split at coldRun
        · exact TcpLayerTopTimersEmitSent.sent_cold_last_send iR iM eR eM before cold
            plan prevMax endSeq now coldRun
        · obtain rfl := ok_inj coldRun; rfl
      · obtain rfl := ok_inj coldRun; rfl
    · obtain rfl := ok_inj coldRun; rfl
  obtain ⟨unsent, _, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨persist, tc2⟩, _, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  obtain ⟨armed, idleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨settled, settleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨queued, more⟩, queuedRun, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  have tailShape := sent_tail_shape armed settled queued sent tc2 more unsent settleRun queuedRun tail
  rw [tailShape.1, tailShape.2.1]
  let beforeIdle := { cold with incarnation.timers.persist := persist }
  have idleRun' : (if idle then alive.Conn.arm_idle iR iM eR eM beforeIdle else ok beforeIdle) = ok armed := idleRun
  cases idle with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at idleRun'
    obtain rfl := ok_inj idleRun'
    exact coldClock
  | true =>
    simp only [↓reduceIte] at idleRun'
    obtain ⟨_, _, _, _, executed, _⟩ :=
      TcpLayerTopHandshakeConnSpecs.arm_idle_spec iR iM eR eM beforeIdle
    rw [idleRun'] at executed
    obtain rfl := ok_inj executed
    exact coldClock

/-- A completed positive-text send records the handoff clock. A control-only
send retains the previous text-send clock. -/
theorem sent_last_send {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    sent.incarnation.last_send =
      if built.plan.text > 0#u64 then now else old.incarnation.last_send := by
  apply sent_walk_prefix iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState _end _occupied _next _max _acked _unacked tupleRun remainder _hs1cold
  rw [sent_after_tuple_last_send iR iM eR eM (tupToConn tuple) sent built.plan
    _ _ _ _ _ _ remainder]
  rw [sent_tuple_last_send iR iM eR eM self5 built.plan end1 old.incarnation.send.max
    now tc1 tuple tupleRun]
  rw [shape5, shape4, shape3, shape2, shape1]

#print axioms sent_last_send

/-- The send tail keeps the retry fields after selecting the deadline. -/
private theorem sent_after_tuple_retry_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (before sent : conn.Conn B E) (plan : output.Plan) (synFin : U8)
    (prevMax endSeq now : U64) (idle timerChanged : Bool)
    (noText : plan.text = 0#u64)
    (remainder : sentAfterTuple iR iM eR eM before plan synFin prevMax endSeq now idle timerChanged = ok sent) :
    sent.incarnation.retrans.retry_since = before.incarnation.retrans.retry_since ∧
      sent.incarnation.retrans.retransmissions = before.incarnation.retrans.retransmissions := by
  unfold sentAfterTuple at remainder
  obtain ⟨coldRow, coldRun, tail⟩ := bind_ok_inv remainder
  have coldKept : coldRow.incarnation.retrans.retry_since = before.incarnation.retrans.retry_since ∧
      coldRow.incarnation.retrans.retransmissions = before.incarnation.retrans.retransmissions := by
    have noChange (kept : ok before = ok coldRow) :
        coldRow.incarnation.retrans.retry_since = before.incarnation.retrans.retry_since ∧
          coldRow.incarnation.retrans.retransmissions = before.incarnation.retrans.retransmissions := by
      obtain rfl := ok_inj kept
      exact ⟨rfl, rfl⟩
    simp only [noText, ↓reduceIte] at coldRun
    split at coldRun
    · split at coldRun
      · exact TcpLayerTopTimersEmitSent.sent_cold_retry_fields iR iM eR eM before
          coldRow plan prevMax endSeq now coldRun
      · exact noChange coldRun
    · exact noChange coldRun
  obtain ⟨unsent, _, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨persist, tc2⟩, _, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  obtain ⟨self6, idleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨self7, settleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨self8, more⟩, queuedRun, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  have tailShape := sent_tail_shape self6 self7 self8 sent tc2 more unsent settleRun queuedRun tail
  let beforeIdle := { coldRow with incarnation.timers.persist := persist }
  have idleRun' : (if idle then alive.Conn.arm_idle iR iM eR eM beforeIdle else ok beforeIdle) = ok self6 := idleRun
  have idleKept : self6.incarnation.retrans = coldRow.incarnation.retrans := by
    cases idle with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at idleRun'
      obtain rfl := ok_inj idleRun'
      rfl
    | true =>
      simp only [↓reduceIte] at idleRun'
      obtain ⟨_, _, _, _, executed, _⟩ :=
        TcpLayerTopHandshakeConnSpecs.arm_idle_spec iR iM eR eM beforeIdle
      rw [idleRun'] at executed
      obtain rfl := ok_inj executed
      rfl
  have sentRetry : sent.incarnation.retrans = coldRow.incarnation.retrans := by
    rw [tailShape.1, tailShape.2.1]
    exact idleKept
  rw [sentRetry]
  exact coldKept

/-- Sending an armed control segment keeps the waiting retry clock and count. -/
theorem sent_keeps_armed_retry {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (noText : built.plan.text = 0#u64)
    (armed : old.incarnation.timers.retransmit ≠ seq.FAR)
    (unheld : old.incarnation.ecn.timer_hold = false)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    sent.incarnation.retrans.retry_since = old.incarnation.retrans.retry_since ∧
      sent.incarnation.retrans.retransmissions = old.incarnation.retrans.retransmissions := by
  apply sent_walk_prefix iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState _end _occupied _next _max _acked _unacked tupleRun remainder _hs1cold
  have armed5 : self5.incarnation.timers.retransmit ≠ seq.FAR := by
    rw [shape5, shape4, shape3, shape2, shape1]
    exact armed
  have unheld5 : self5.incarnation.ecn.timer_hold = false := by
    rw [shape5, shape4, shape3, shape2, shape1]
    exact unheld
  have tupleKept := sent_tup_keeps_armed_stall iR iM eR eM self5 built.plan end1
    old.incarnation.send.max now tc1 tuple noText armed5 unheld5 tupleRun
  have nativeRetry : self5.incarnation.retrans = old.incarnation.retrans := by
    rw [shape5, shape4, shape3, shape2, shape1]
  obtain ⟨clock, count⟩ := sent_after_tuple_retry_fields iR iM eR eM (tupToConn tuple)
    sent built.plan _ _ _ _ _ _ noText remainder
  exact ⟨clock.trans (tupleKept.1.trans (congrArg conn.RetransLimits.retry_since nativeRetry)),
    count.trans (tupleKept.2.trans (congrArg conn.RetransLimits.retransmissions nativeRetry))⟩

/-- The first wire control send records its own clock and starts with no retries. -/
theorem sent_starts_wire_retry {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (noText : built.plan.text = 0#u64)
    (control : (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (unarmed : old.incarnation.timers.retransmit = seq.FAR)
    (stopped : old.incarnation.send.max = old.incarnation.send.una)
    (fresh : old.retrans.first_handoff = .None)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    sent.incarnation.retrans.retry_since = now ∧
      sent.incarnation.retrans.retransmissions = 0#u8 := by
  apply sent_walk_prefix iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState _end occupied _next _max _acked _unacked tupleRun remainder _hs1cold
  have unarmed5 : self5.incarnation.timers.retransmit = seq.FAR := by
    rw [shape5, shape4, shape3, shape2, shape1]
    exact unarmed
  have fresh5 : self5.retrans.first_handoff = .None := by
    rw [shape5, shape4, shape3, shape2, shape1]
    exact fresh
  have stopped5 : old.incarnation.send.max = self5.incarnation.send.una := by
    rw [shape5, shape4, shape3, shape2, shape1]
    exact stopped
  obtain ⟨origin, retries⟩ := sent_tup_starts_wire_retry iR iM eR eM self5 built.plan end1
    old.incarnation.send.max now tc1 tuple noText (occupied.mpr (Or.inr control)) unarmed5 stopped5
    fresh5 tupleRun
  obtain ⟨clock, count⟩ := sent_after_tuple_retry_fields iR iM eR eM (tupToConn tuple)
    sent built.plan _ _ _ _ _ _ noText remainder
  exact ⟨clock.trans origin, count.trans retries⟩

end TcpLayerTopTimersBurstSent
