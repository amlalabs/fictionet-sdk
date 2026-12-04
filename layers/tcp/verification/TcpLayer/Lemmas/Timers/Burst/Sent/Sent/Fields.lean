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
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Emit.Sent.SentColdTimerEnd
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec

/-! # TcpLayerTopTimersBurstSent: the fields after a FIN, Karn's state and the cold tail sent keeps -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows
open TcpLayerStepClock
open TcpLayerTopTimersWake (far_val)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstSent

/-! ## 2. `output.Conn.sent` strictly decreases `rowBurstLt` -/

theorem after_fin_sent_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (h : output.Conn.after_fin_sent iR iM eR eM c = ok c') :
    c' = { c with incarnation.state := c'.incarnation.state, reopen := c'.reopen } ∧
    (c'.incarnation.state = c.incarnation.state ∨
     (c.incarnation.state = .SynReceived ∧ c'.incarnation.state = .FinWait1) ∨
     (c.incarnation.state = .Established ∧ c'.incarnation.state = .FinWait1) ∨
     (c.incarnation.state = .CloseWait ∧ c'.incarnation.state = .LastAck)) ∧
    (c'.reopen = c.reopen ∨
      (c.reopen.from_tw = true ∧ c'.reopen.from_tw = false)) := by
  have selected := TcpLayerTopTimersEmitSent.after_fin_sent_spec iR iM eR eM c
  rw [selected] at h
  obtain rfl := ok_inj h
  refine ⟨rfl, ?_, ?_⟩
  · cases hst : c.incarnation.state <;> simp [hst]
  · cases hst : c.incarnation.state <;> simp [hst]
    cases htw : c.reopen.from_tw <;> simp [htw]

theorem sent_karn_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (sq en pm now : U64)
    (h : output.Conn.sent_karn iR iM eR eM c sq en pm now = ok c') :
    c' = { c with incarnation.karn := c'.incarnation.karn } := by
  unfold output.Conn.sent_karn at h
  split at h
  · obtain rfl := ok_inj h; rfl
  · obtain ⟨⟨s, b⟩, hsb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hs_eq : s = c.incarnation.agreed.stamps := by
      cases hs : c.incarnation.agreed.stamps <;> rw [hs] at hsb <;> exact (Prod.mk.inj (ok_inj hsb)).1.symm
    split at h <;> (obtain rfl := ok_inj h; rw [hs_eq])

private theorem sent_cold_tail_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (pl : output.Plan) (pm endSeq now : U64)
    (h : TcpLayerTopTimersEmitSent.sentColdTail iR iM eR eM c pl pm endSeq now = ok c') :
    c' = { c with
      incarnation.cold_mask := c'.incarnation.cold_mask, incarnation.probe_answered := c'.incarnation.probe_answered,
      incarnation.retrans := c'.incarnation.retrans, incarnation.ecn := c'.incarnation.ecn, incarnation.send_cold := c'.incarnation.send_cold } ∧
    c'.incarnation.send_cold.rxt = c.incarnation.send_cold.rxt ∧
    (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    (c'.incarnation.probe_answered = c.incarnation.probe_answered ∨
      (c.incarnation.probe_answered = conn.Answered.Yes ∧ c'.incarnation.probe_answered = conn.Answered.No)) ∧
    c'.incarnation.send_cold.iw_sent = c.incarnation.send_cold.iw_sent ∧
    c'.retrans.first_handoff = c.retrans.first_handoff ∧
    c'.ecn.timer_hold = c.ecn.timer_hold := by
  unfold TcpLayerTopTimersEmitSent.sentColdTail at h
  obtain ⟨self1, hs1, h⟩ := bind_ok_inv h
  have hs1_f : self1 = { c with incarnation.probe_answered := self1.incarnation.probe_answered, incarnation.retrans := self1.incarnation.retrans } ∧
      (self1.incarnation.probe_answered = c.incarnation.probe_answered ∨
        (c.incarnation.probe_answered = conn.Answered.Yes ∧ self1.incarnation.probe_answered = conn.Answered.No)) ∧
      self1.retrans.first_handoff = c.retrans.first_handoff := by
    split at hs1
    · rw [TcpLayerTopTimersEmitSent.sent_zwp_spec] at hs1
      obtain rfl := ok_inj hs1
      split
      · exact ⟨rfl, Or.inl rfl, rfl⟩
      · dsimp only
        split
        · refine ⟨rfl, ?_, rfl⟩
          cases c.incarnation.probe_answered
          · exact Or.inl rfl
          · exact Or.inr ⟨rfl, rfl⟩
        · exact ⟨rfl, Or.inl rfl, rfl⟩
    · obtain rfl := ok_inj hs1; exact ⟨rfl, Or.inl rfl, rfl⟩
  obtain ⟨⟨e, b⟩, heb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have he_eq : e = self1.incarnation.agreed.ecn := by
    cases he : self1.incarnation.agreed.ecn <;> rw [he] at heb <;> exact (Prod.mk.inj (ok_inj heb)).1.symm
  simp only [lift, bind_ok] at h
  obtain ⟨self2, hs2, h⟩ := bind_ok_inv h
  have hs2_f : self2 = { self1 with incarnation.cold_mask := self2.incarnation.cold_mask, incarnation.ecn := self2.incarnation.ecn } ∧
      (self2.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (self1.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      self2.ecn.timer_hold = self1.ecn.timer_hold := by
    split at hs2
    · obtain ⟨mask, run, deferred⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM _
      rw [run] at hs2
      obtain rfl := ok_inj hs2
      exact ⟨by rw [he_eq], deferred, rfl⟩
    · obtain rfl := ok_inj hs2; exact ⟨by rw [he_eq], rfl, rfl⟩
  obtain ⟨⟨r, b1⟩, hr, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hr_eq : r = self2.incarnation.congestion.recovery := by
    cases hr0 : self2.incarnation.congestion.recovery <;> rw [hr0] at hr <;> exact (Prod.mk.inj (ok_inj hr)).1.symm
  obtain ⟨timed, timedRun, timedFrame, _⟩ := TcpLayerTopTimersEmitSent.timer_resent_end_spec
    self2.incarnation.send_cold self2.incarnation.send.una self2.incarnation.send.iss pl.seq pm endSeq self2.incarnation.send.window (pl.flags &&& arrive.SYN) b1
  rw [timedRun, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨sc, hsc, h⟩ := bind_ok_inv h
  have hsc_fields : sc.rxt = self2.incarnation.send_cold.rxt ∧ sc.iw_sent = self2.incarnation.send_cold.iw_sent := by
    have timedFields : timed.rxt = self2.incarnation.send_cold.rxt ∧ timed.iw_sent = self2.incarnation.send_cold.iw_sent := by
      rw [timedFrame]
      exact ⟨rfl, rfl⟩
    split at hsc
    · obtain ⟨rr, hround⟩ := TcpLayerTopTimersEmitSent.round_sent_spec timed _ _ _ _
      rw [hround] at hsc
      obtain rfl := ok_inj hsc; exact timedFields
    · obtain rfl := ok_inj hsc; exact timedFields
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨s, _⟩, hs, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hs_eq : s = self2.incarnation.agreed.stamps := by
    cases hs0 : self2.incarnation.agreed.stamps <;> rw [hs0] at hs <;> exact (Prod.mk.inj (ok_inj hs)).1.symm
  have hfin : c' = { self2 with incarnation.send_cold := c'.incarnation.send_cold } ∧ c'.incarnation.send_cold.rxt = sc.rxt ∧ c'.incarnation.send_cold.iw_sent = sc.iw_sent := by
    split at h
    · split at h
      · obtain rfl := ok_inj h; exact ⟨by rw [hs_eq, hr_eq], rfl, rfl⟩
      · obtain rfl := ok_inj h; exact ⟨by rw [hs_eq, hr_eq], rfl, rfl⟩
    · obtain rfl := ok_inj h; exact ⟨by rw [hs_eq, hr_eq], rfl, rfl⟩
  refine ⟨by rw [hfin.1, hs2_f.1, hs1_f.1], by rw [hfin.2.1, hsc_fields.1, hs2_f.1, hs1_f.1],
    by rw [hfin.1, hs2_f.2.1, hs1_f.1], by rw [hfin.1, hs2_f.1]; exact hs1_f.2.1,
    by rw [hfin.2.2, hsc_fields.2, hs2_f.1, hs1_f.1],
    by rw [hfin.1, hs2_f.1]; exact hs1_f.2.2,
    by rw [hfin.1, hs2_f.2.2, hs1_f.1]⟩

theorem sent_cold_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (pl : output.Plan) (pm endSeq now : U64)
    (h : output.Conn.sent_cold iR iM eR eM c pl pm endSeq now = ok c') :
    c' = { c with
      incarnation.cold_mask := c'.incarnation.cold_mask, incarnation.probe_answered := c'.incarnation.probe_answered,
      incarnation.retrans := c'.incarnation.retrans, incarnation.ecn := c'.incarnation.ecn, incarnation.send_cold := c'.incarnation.send_cold } ∧
    c'.incarnation.send_cold.rxt = c.incarnation.send_cold.rxt ∧
    (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    (c'.incarnation.probe_answered = c.incarnation.probe_answered ∨
      (c.incarnation.probe_answered = conn.Answered.Yes ∧ c'.incarnation.probe_answered = conn.Answered.No)) ∧
    c'.retrans.first_handoff = c.retrans.first_handoff ∧
    c'.ecn.timer_hold = c.ecn.timer_hold := by
  rw [TcpLayerTopTimersEmitSent.sent_cold_eq] at h
  split at h
  · split at h
    · obtain rfl := ok_inj h
      exact ⟨rfl, rfl, rfl, Or.inl rfl, rfl, rfl⟩
    · obtain ⟨h1, h2, h3, h4, _, marker, hold⟩ := sent_cold_tail_fields iR iM eR eM _ c' pl pm endSeq now h
      exact ⟨h1, h2, h3, h4, marker, hold⟩
  · obtain ⟨h1, h2, h3, h4, _, marker, hold⟩ := sent_cold_tail_fields iR iM eR eM _ c' pl pm endSeq now h
    exact ⟨h1, h2, h3, h4, marker, hold⟩

theorem sent_cold_count {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (pl : output.Plan) (pm endSeq now : U64)
    (run : output.Conn.sent_cold iR iM eR eM c pl pm endSeq now = ok c') :
    c'.incarnation.send_cold.iw_sent =
      if (c.incarnation.cold_mask &&& conn.COLD_IW) != 0#u8
      then (TcpLayerTopTimersEmitSent.scIW c pl pm endSeq).iw_sent
      else c.incarnation.send_cold.iw_sent := by
  rw [TcpLayerTopTimersEmitSent.sent_cold_eq] at run
  split at run
  · rw [ite_eq_left (by assumption)]
    split at run
    · obtain rfl := ok_inj run
      rfl
    · exact (sent_cold_tail_fields iR iM eR eM _ c' pl pm endSeq now run).2.2.2.2.1
  · rw [ite_eq_right (by assumption)]
    exact (sent_cold_tail_fields iR iM eR eM _ c' pl pm endSeq now run).2.2.2.2.1

theorem scIW_count_congr {B E : Type} (c d : conn.Conn B E)
    (pl : output.Plan) (prevMax endSeq : U64)
    (same : c.incarnation.send_cold.iw_sent = d.incarnation.send_cold.iw_sent) :
    (TcpLayerTopTimersEmitSent.scIW c pl prevMax endSeq).iw_sent =
      (TcpLayerTopTimersEmitSent.scIW d pl prevMax endSeq).iw_sent := by
  unfold TcpLayerTopTimersEmitSent.scIW
  split <;> simp only [same]

theorem offer_window_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (h : arrive.Conn.offer_window iR iM eR eM c = ok c') :
    c' = { c with incarnation.recv := c'.incarnation.recv } := by
  unfold arrive.Conn.offer_window at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h; rfl

theorem offered_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (f : U16)
    (h : arrive.Conn.offered iR iM eR eM c f = ok c') :
    c' = { c with incarnation.recv := c'.incarnation.recv } := by
  unfold arrive.Conn.offered at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h; rfl

theorem offered_syn_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (f : U16)
    (h : arrive.Conn.offered_syn iR iM eR eM c f = ok c') :
    c' = { c with incarnation.recv := c'.incarnation.recv } := by
  unfold arrive.Conn.offered_syn at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h; rfl

theorem burst_fields_congr {B E : Type} (now : U64) (a b : conn.Conn B E)
    (h1 : a.incarnation.probe_answered = b.incarnation.probe_answered) (h2 : a.reset = b.reset)
    (h3 : a.incarnation.state = b.incarnation.state) (h4 : a.incarnation.cold_mask = b.incarnation.cold_mask)
    (h5 : a.reopen = b.reopen) (h6 : a.incarnation.timers.time_wait = b.incarnation.timers.time_wait)
    (h7 : a.incarnation.timers.idle = b.incarnation.timers.idle) (h8 : a.incarnation.timers.retransmit = b.incarnation.timers.retransmit)
    (h9 : a.incarnation.timers.ack = b.incarnation.timers.ack) (h10 : a.incarnation.isn = b.incarnation.isn) (h11 : a.incarnation.send = b.incarnation.send)
    (h12 : a.incarnation.resend = b.incarnation.resend) (h13 : a.incarnation.send_cold = b.incarnation.send_cold)
    (h14 : a.incarnation.keep_alive_owed = b.incarnation.keep_alive_owed) (h15 : a.incarnation.ack_owed = b.incarnation.ack_owed)
    (sameFarTimeWait : a.incarnation.tw_at_far = b.incarnation.tw_at_far) :
    probeAnsBit a = probeAnsBit b ∧ tickingCount now a = tickingCount now b ∧
    resetBit a = resetBit b ∧ rowSendProgress a = rowSendProgress b := by
  refine ⟨by unfold probeAnsBit; rw [h1, h5], by unfold tickingCount; rw [h3, h4, sameFarTimeWait, h6, h7, h8, h9],
    by unfold resetBit; rw [h2], ?_⟩
  unfold rowSendProgress synUnsentBit resendRank; simp only [h3, h4, h10, h11, h12, h13, h14, h15]

end TcpLayerTopTimersBurstSent
