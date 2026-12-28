import TcpLayer.Effect.Arrive.OfferWindow
import TcpLayer.Effect.Arrive.Offered
import TcpLayer.Effect.Arrive.OfferedSyn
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
import TcpLayer.Effect.Output.SentKarn
import TcpLayer.Effect.Output.Sent
import TcpLayer.Lemmas.Timers.Burst.Sent.Bits

/-! # TcpLayerTopTimersBurstSent: the fields after a FIN, Karn's state and the cold tail sent keeps -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows
open TcpLayerStepClock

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
    cases reopen : c.reopen
    simp only [reopen] at htw ⊢
    cases htw
    rfl

theorem sent_karn_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (sq en pm now : U64)
    (h : output.Conn.sent_karn iR iM eR eM c sq en pm now = ok c') :
    c' = { c with incarnation.karn := c'.incarnation.karn } := by
  rw [TcpEffect.sent_karn_eq] at h
  obtain rfl := ok_inj h
  unfold TcpEffect.sentKarnValue
  split
  · rfl
  · cases active : c.incarnation.karn.active <;> simp [active]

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
  obtain ⟨timed, timedRun, timedFrame, _⟩ := TcpLayerTopTimersEmitSent.timer_resent_spec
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
  obtain ⟨_, hcnt⟩ := TcpLayerTopTimersEmitSent.sent_cold_counted iR iM eR eM h
  rw [TcpLayerTopTimersEmitSent.sent_cold_eq iR iM eR eM c pl pm endSeq now hcnt] at h
  split at h
  · split at h
    · obtain rfl := ok_inj h
      exact ⟨rfl, rfl, rfl, Or.inl rfl, rfl, rfl⟩
    · obtain ⟨h1, h2, h3, h4, _, marker, hold⟩ := sent_cold_tail_fields iR iM eR eM _ c' pl pm endSeq now h
      exact ⟨h1, h2, h3, h4, marker, hold⟩
  · obtain ⟨h1, h2, h3, h4, _, marker, hold⟩ := sent_cold_tail_fields iR iM eR eM _ c' pl pm endSeq now h
    exact ⟨h1, h2, h3, h4, marker, hold⟩

/-- The cold state of a send writes only the probe clock and the probe mark of the retry
limits. -/
theorem sent_cold_retrans {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row sent : conn.Conn B E} {plan : output.Plan} {prevMax endSeq now : U64}
    (run : output.Conn.sent_cold iR iM eR eM row plan prevMax endSeq now = ok sent) :
    sent.incarnation.retrans = { row.incarnation.retrans with
      probe_since := sent.incarnation.retrans.probe_since
      probe_seen := sent.incarnation.retrans.probe_seen } := by
  have tail {before : conn.Conn B E}
      (ran : TcpEffect.SentColdTxRun iR iM eR eM before plan prevMax endSeq now sent) :
      sent.incarnation.retrans = { before.incarnation.retrans with
        probe_since := sent.incarnation.retrans.probe_since
        probe_seen := sent.incarnation.retrans.probe_seen } := by
    obtain @⟨self1, self2, _, _, zwp, ecn, _, _⟩ := ran
    have marked : self1.incarnation.retrans = { before.incarnation.retrans with
        probe_since := self1.incarnation.retrans.probe_since
        probe_seen := self1.incarnation.retrans.probe_seen } := by
      cases zwp with
      | probe _ wrote =>
        rw [TcpEffect.sent_zwp_eq] at wrote
        obtain rfl := ok_inj wrote
        unfold TcpEffect.sentZwpRow
        split <;> rfl
      | open_win _ => rfl
    have kept : self2.incarnation.retrans = self1.incarnation.retrans := by
      cases ecn with
      | clear_cwr _ refreshed =>
        obtain ⟨mask, stored, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
          { self1 with incarnation := { self1.incarnation with
            ecn := { self1.incarnation.ecn with cwr_owed := false } } }
        obtain rfl := ok_inj (stored.symm.trans refreshed)
        rfl
      | keep _ => rfl
    change self2.incarnation.retrans = { before.incarnation.retrans with
      probe_since := self2.incarnation.retrans.probe_since
      probe_seen := self2.incarnation.retrans.probe_seen }
    rw [kept]
    exact marked
  cases (TcpEffect.sent_cold_effect iR iM eR eM row plan prevMax endSeq now sent).mp run with
  | iw_only _ _ _ => rfl
  | iw_and_tx _ _ _ ran => have kept := tail ran; exact kept
  | no_iw _ _ ran => have kept := tail ran; exact kept

theorem sent_cold_count {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (pl : output.Plan) (pm endSeq now : U64)
    (run : output.Conn.sent_cold iR iM eR eM c pl pm endSeq now = ok c') :
    c'.incarnation.send_cold.iw_sent =
      if (c.incarnation.cold_mask &&& conn.COLD_IW) != 0#u8
      then (TcpLayerTopTimersEmitSent.scIW c pl pm endSeq).iw_sent
      else c.incarnation.send_cold.iw_sent := by
  obtain ⟨_, hcnt⟩ := TcpLayerTopTimersEmitSent.sent_cold_counted iR iM eR eM run
  rw [TcpLayerTopTimersEmitSent.sent_cold_eq iR iM eR eM c pl pm endSeq now hcnt] at run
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
  cases (TcpEffect.offer_window_effect iR iM eR eM c c').mp h with
  | offered => rfl

theorem offered_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (f : U16)
    (h : arrive.Conn.offered iR iM eR eM c f = ok c') :
    c' = { c with incarnation.recv := c'.incarnation.recv } := by
  cases (TcpEffect.offered_effect iR iM eR eM c f c').mp h with
  | offered => rfl

theorem offered_syn_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (f : U16)
    (h : arrive.Conn.offered_syn iR iM eR eM c f = ok c') :
    c' = { c with incarnation.recv := c'.incarnation.recv } := by
  cases (TcpEffect.offered_syn_effect iR iM eR eM c f c').mp h with
  | offered => rfl

/-- Step 3 of `output.Conn.sent`: the end of the sequence space the segment uses, and
`Conn::after_fin_sent` for a FIN. -/
theorem sent_end_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c self2 self3 : conn.Conn B E) (built : output.Built) (dataEnd end1 : U64) (repairFin again : Bool)
    (baseState : self2.incarnation.state = c.incarnation.state)
    (baseReopen : self2.reopen = c.reopen)
    (baseFin : self2.incarnation.send.fin = c.incarnation.send.fin)
    (run : TcpEffect.SentEndRun iR iM eR eM self2 built.plan built.header repairFin again self3 dataEnd
      end1) :
    self3 = { self2 with incarnation.state := self3.incarnation.state, reopen := self3.reopen, incarnation.send := { self2.incarnation.send with fin := self3.incarnation.send.fin }, flight := self3.flight } ∧
      (self3.incarnation.state = c.incarnation.state ∨
       (c.incarnation.state = .SynReceived ∧ self3.incarnation.state = .FinWait1) ∨
       (c.incarnation.state = .Established ∧ self3.incarnation.state = .FinWait1) ∨
       (c.incarnation.state = .CloseWait ∧ self3.incarnation.state = .LastAck)) ∧
      (self3.reopen = c.reopen ∨
        (c.reopen.from_tw = true ∧ self3.reopen.from_tw = false)) ∧
      end1.val = built.plan.seq.val + built.plan.text.val +
        (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8 then 1 else 0) +
        (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8 then 1 else 0) ∧
      (end1 ≠ built.plan.seq ↔ (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)) ∧
      (self3.incarnation.state = .Established → c.incarnation.state = .Established ∧ self3.incarnation.send.fin = c.incarnation.send.fin) ∧
      ((((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
        c.incarnation.state = .SynReceived → self3.incarnation.state = .FinWait1) := by
  let sf := TcpEffect.sentSynFin built.plan
  have synValue : (TcpEffect.sentHasSyn built.plan).val =
      (if (sf &&& arrive.SYN) != 0#u8 then 1 else 0) := from_u64_bool_val _
  have finValue : (TcpEffect.sentHasFin built.plan).val =
      (if (sf &&& arrive.FIN) != 0#u8 then 1 else 0) := from_u64_bool_val _
  have advances {endSeq textEnd synEnd : U64}
      (hasControl : sf ≠ 0#u8) (text : built.plan.seq + built.plan.text = ok textEnd)
      (syn : textEnd + TcpEffect.sentHasSyn built.plan = ok synEnd)
      (fin : synEnd + TcpEffect.sentHasFin built.plan = ok endSeq) :
      endSeq.val = built.plan.seq.val + built.plan.text.val +
        (if (sf &&& arrive.SYN) != 0#u8 then 1 else 0) +
        (if (sf &&& arrive.FIN) != 0#u8 then 1 else 0) ∧
      (endSeq ≠ built.plan.seq ↔ (0 < built.plan.text.val ∨ sf ≠ 0#u8)) := by
    have textValue := Library.add_val text
    have synEndValue := Library.add_val syn
    have endValue := Library.add_val fin
    have occupied : (if (sf &&& arrive.SYN) != 0#u8 then 1 else 0) +
        (if (sf &&& arrive.FIN) != 0#u8 then 1 else 0) ≥ 1 := by
      rcases syn_fin_nonzero_has_bit built.plan.flags hasControl with synBit | finBit
      · simp [sf, TcpEffect.sentSynFin, synBit]
      · simp [sf, TcpEffect.sentSynFin, finBit]
    refine ⟨by omega, ⟨fun _ => Or.inr hasControl, fun _ equal => ?_⟩⟩
    have equalValue := congrArg UScalar.val equal
    omega
  cases run with
  | plain noControl text =>
    have synBit : (((0#u8 : U8) &&& arrive.SYN) != 0#u8) = false := by rw [arrive.SYN_eq]; decide
    have finBit : (((0#u8 : U8) &&& arrive.FIN) != 0#u8) = false := by rw [arrive.FIN_eq]; decide
    have noControl' : built.plan.flags &&& (arrive.SYN ||| arrive.FIN) = 0#u8 := noControl
    have textValue := Library.add_val text
    refine ⟨rfl, Or.inl baseState, Or.inl baseReopen,
      by simp [noControl', synBit, finBit, textValue], ?_,
      fun established => ⟨baseState.symm.trans established, baseFin⟩, ?_⟩
    · rw [noControl']
      constructor
      · intro different
        suffices 0 < built.plan.text.val from Or.inl this
        by_contra notPositive
        exact different (UScalar.eq_of_val_eq (by omega))
      · rintro (positive | impossible) equal
        · have equalValue := congrArg UScalar.val equal
          omega
        · exact impossible rfl
    · rw [noControl', finBit]
      intro impossible
      cases impossible
  | syn_only hasControl noFin text syn fin =>
    obtain ⟨endValue, progress⟩ := advances hasControl text syn fin
    refine ⟨rfl, Or.inl baseState, Or.inl baseReopen, endValue, progress,
      fun established => ⟨baseState.symm.trans established, baseFin⟩, ?_⟩
    intro finBit _
    have zero := congrArg UScalar.val noFin
    change (TcpEffect.sentHasFin built.plan).val = 0 at zero
    change ((sf &&& arrive.FIN) != 0#u8) = true at finBit
    rw [finValue, finBit] at zero
    cases zero
  | with_fin hasControl _ text _ _ afterFin syn fin =>
    obtain ⟨endValue, progress⟩ := advances hasControl text syn fin
    obtain ⟨fields, state, reopen⟩ := after_fin_sent_fields iR iM eR eM _ _ afterFin
    rw [baseState] at state
    rw [baseReopen] at reopen
    refine ⟨by rw [fields], state, reopen, endValue, progress, ?_, ?_⟩
    · intro established
      rw [TcpLayerTopTimersEmitSent.after_fin_sent_spec] at afterFin
      obtain rfl := ok_inj afterFin
      cases phase : self2.incarnation.state <;> simp [phase] at established
    · intro _ synReceived
      rw [TcpLayerTopTimersEmitSent.after_fin_sent_spec] at afterFin
      obtain rfl := ok_inj afterFin
      have phase := baseState.trans synReceived
      simp [phase]

end TcpLayerTopTimersBurstSent
