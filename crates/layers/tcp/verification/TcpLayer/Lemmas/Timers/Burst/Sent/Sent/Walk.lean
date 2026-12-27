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
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.Rows.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Burst.Rows.ArmIdleWithFar
import TcpLayer.Lemmas.Timers.Burst.Rows.TickIfNotDeferredBurstLe
import TcpLayer.Lemmas.Emit.Sent.Handoff
import TcpLayer.Lemmas.Emit.Sent.StallNative
import TcpLayer.Lemmas.Timers.Burst.Sent.ColdTail
import TcpLayer.Lemmas.Timers.Burst.Sent.CursorSteps.SentIdleFacts
import TcpLayer.Lemmas.Timers.Burst.Sent.CursorSteps.SentStep6Idle
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Fields
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tup.SentTupCursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tup.SentTupleKept
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk.Prefix
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec

/-! # TcpLayerTopTimersBurstSent: sent_walk -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows
open TcpLayerStepClock

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstSent

/-- One walk of the translated `output.Conn.sent`: the sender cursor, and the burst
decrease under the burst premises. -/
theorem sent_walk {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (h : output.Conn.sent iR iM eR eM c built now = ok c1) :
    (∃ endSeq : U64, SentCursor c built.plan c1 endSeq ∧
      (1000 ≤ c.incarnation.rtt.rto.val → c1.incarnation.rtt = c.incarnation.rtt ∧
        (c1.incarnation.timers.retransmit = c.incarnation.timers.retransmit ∨
          c1.incarnation.timers.retransmit.val = min (now.val + min c.incarnation.rtt.rto.val seq.FAR.val) U64.max) ∧
        (endSeq ≠ built.plan.seq → c.incarnation.timers.retransmit = seq.FAR →
          c.ecn.timer_hold = false →
          c1.incarnation.timers.retransmit.val = min (now.val + min c.incarnation.rtt.rto.val seq.FAR.val) U64.max) ∧
        (c.ecn.timer_hold = true → c.timers.retransmit.val ≤ c1.timers.retransmit.val) ∧
        (c.incarnation.timers.retransmit ≠ seq.FAR →
          c.incarnation.timers.retransmit.val ≤ c1.incarnation.timers.retransmit.val) ∧
        (endSeq ≠ built.plan.seq → built.plan.seq = c.incarnation.send.una →
          c.incarnation.send.una.val ≤ c.incarnation.send.max.val →
          (c.ecn.timer_hold = true → c.retrans.first_handoff = .Deferred →
            built.plan.seq.val < c.incarnation.send.max.val) →
          c1.incarnation.timers.retransmit ≠ seq.FAR →
          min (now.val + min c.incarnation.rtt.rto.val seq.FAR.val) U64.max ≤
            c1.incarnation.timers.retransmit.val)) ∧
      (1000 ≤ c.incarnation.rtt.rto.val → c1.incarnation.send_cold.iw_sent = if built.plan.text > 0#u64 then
          if (c.incarnation.cold_mask &&& (conn.COLD_TX ||| conn.COLD_IW)) != 0#u8 then
            if (c.incarnation.cold_mask &&& conn.COLD_IW) != 0#u8
            then (TcpLayerTopTimersEmitSent.scIW c built.plan c.incarnation.send.max endSeq).iw_sent
            else c.incarnation.send_cold.iw_sent
          else c.incarnation.send_cold.iw_sent
        else c.incarnation.send_cold.iw_sent) ∧
      (1000 ≤ c.incarnation.rtt.rto.val → c1.incarnation.state = .Established →
        c.incarnation.state = .Established ∧ c1.incarnation.send.fin = c.incarnation.send.fin) ∧
      (1000 ≤ c.incarnation.rtt.rto.val → c.incarnation.state = .SynReceived →
        (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
        c1.incarnation.state = .FinWait1)) ∧
    (c.incarnation.send.next.val < seq.LIMIT.val →
     c.incarnation.send.max.val < seq.LIMIT.val →
     c.incarnation.send.iss.val ≤ c.incarnation.send.una.val →
     c.incarnation.send.iss.val ≤ c.incarnation.send.next.val →
     c.incarnation.send.next.val ≤ c.incarnation.send.max.val →
     c.incarnation.send.una.val ≤ c.incarnation.send.max.val →
     1000 ≤ c.incarnation.rtt.rto.val →
     (c.incarnation.state ≠ .TimeWait → c.settings.keep_alive_ms = seq.FAR ∨ 1 ≤ c.settings.keep_alive_ms.val) →
     (c.incarnation.state ≠ .TimeWait → c.settings.user_timeout_ms = seq.FAR ∨ 1 ≤ c.settings.user_timeout_ms.val) →
     IdleDeadlineOk c →
     QuietClocks c →
     PlanFacts c built.plan →
     (c.incarnation.state = .SynReceived → c.incarnation.send.fin = .None → (built.plan.flags &&& arrive.FIN) = 0#u8) →
     SentRowProgress now c c1 built.plan) := by
  have hsent_run := h
  apply sent_walk_prefix iR iM eR eM now c c1 built h
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tup
    hs1_eq hs2_eq hs3_eq hs4_eq hs5_eq hs1_no hs1_resend hs1_cur hidle_iff hs2_ka hs2_idle _hs2_lka
    hs3_st hs3_reopen hs3_established hs3_fin hend1_v hend1_ne hnext1_v hmax1_v hs5_ack_t hs5_ack_f tupleRun remainder _hs1cold
  let syn_fin := built.plan.flags &&& (arrive.SYN ||| arrive.FIN)
  have htup_cur := sent_tup_cursor iR iM eR eM self5 built.plan end1 c.incarnation.send.max now tc1 tup tupleRun
  have htup_all := fun hrto5 =>
    sent_tup_facts_with_timer iR iM eR eM self5 built.plan end1 c.incarnation.send.max now tc1 hrto5 tup tupleRun
  unfold sentAfterTuple at remainder
  obtain ⟨self6_cold, hs6_cold, h⟩ := bind_ok_inv remainder
  obtain ⟨unsent_v, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨pers1, tc2⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨self6, hs6, h⟩ := bind_ok_inv h
  obtain ⟨self7, hs7, h⟩ := bind_ok_inv h
  obtain ⟨⟨self8, b_mt⟩, hs8, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  let c_tup := tupToConn tup
  have ⟨coldRetry, coldHandoff⟩ :
      self6_cold.incarnation.retrans.retry_since = c_tup.incarnation.retrans.retry_since ∧
      self6_cold.incarnation.retrans.first_handoff = c_tup.incarnation.retrans.first_handoff := by
    split at hs6_cold
    · split at hs6_cold
      · split at hs6_cold
        · exact ⟨(TcpLayerTopTimersEmitSent.sent_cold_history_fields iR iM eR eM c_tup self6_cold
            built.plan c.incarnation.send.max end1 now hs6_cold).1,
            (sent_cold_fields iR iM eR eM c_tup self6_cold
              built.plan c.incarnation.send.max end1 now hs6_cold).2.2.2.2.1⟩
        · obtain rfl := ok_inj hs6_cold; exact ⟨rfl, rfl⟩
      · obtain rfl := ok_inj hs6_cold; exact ⟨rfl, rfl⟩
    · obtain rfl := ok_inj hs6_cold; exact ⟨rfl, rfl⟩
  have hs6_cold_f : self6_cold = { c_tup with
        incarnation.cold_mask := self6_cold.incarnation.cold_mask,
        incarnation.probe_answered := self6_cold.incarnation.probe_answered, incarnation.retrans := self6_cold.incarnation.retrans,
        incarnation.ecn := self6_cold.incarnation.ecn, incarnation.send_cold := self6_cold.incarnation.send_cold } ∧
      self6_cold.incarnation.send_cold.rxt = c_tup.incarnation.send_cold.rxt ∧
      (self6_cold.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c_tup.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (self6_cold.incarnation.probe_answered = c_tup.incarnation.probe_answered ∨
        (c_tup.incarnation.probe_answered = conn.Answered.Yes ∧ self6_cold.incarnation.probe_answered = conn.Answered.No)) := by as_aux_lemma =>
    split at hs6_cold
    · split at hs6_cold
      · split at hs6_cold
        · obtain ⟨shape, rxt, mask, probe, _, _⟩ := sent_cold_fields iR iM eR eM c_tup
            self6_cold built.plan c.incarnation.send.max end1 now hs6_cold
          exact ⟨shape, rxt, mask, probe⟩
        · obtain rfl := ok_inj hs6_cold; exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
      · obtain rfl := ok_inj hs6_cold; exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
    · obtain rfl := ok_inj hs6_cold; exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
  let c_pre6 : conn.Conn B E := { self6_cold with incarnation.timers := { self6_cold.incarnation.timers with persist := pers1 } }
  have hs6_op : (if idle = true then alive.Conn.arm_idle iR iM eR eM c_pre6 else ok c_pre6) = ok self6 := hs6
  have hs5_core := sent_selected_fields c self1 self2 self3 self4 self5 next1 max1 _ _
    hs1_eq hs2_eq hs3_eq hs4_eq hs5_eq
  obtain ⟨s5_st, s5_res, s5_rxt, s5_kao, s5_kaf, s5_os, s5_pr, s5_iss, s5_una, s5_nxt, s5_max, s5_win,
    s5_rtt, s5_isn, s5_pa, s5_rst, s5_kms, s5_ums, -, s5_reo3, s5_tw, s5_ret, s5_id, s5_cm, s5_lka⟩ := hs5_core
  have tailShape := sent_tail_shape self6 self7 self8 c1 tc2 b_mt unsent_v hs7 hs8 h
  have armShape := sent_arm_idle_keep iR iM eR eM idle c_pre6 self6 hs6_op
  clear remainder hs6
  -- The sender cursor follows from the native writes alone.
  have hcur : SentCursor c built.plan c1 end1 := by as_aux_lemma =>
    have rec5 : self5.incarnation.congestion.recovery = c.incarnation.congestion.recovery := by
      rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq]; exact hs1_cur.1
    have end5 : self5.incarnation.send_cold.timer_resent = c.incarnation.send_cold.timer_resent := by
      rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq]; exact hs1_cur.2.1
    have cm5 : self5.incarnation.cold_mask = c.incarnation.cold_mask := by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
    obtain ⟨hc1_shape, hs7_shape, _⟩ :=
      tailShape
    exact sent_cursor_assemble c self1 self5 c_tup self6_cold c_pre6 self6 self7 c1 built.plan
      end1 next1 max1 hend1_v hend1_ne hnext1_v hmax1_v hs1_no.1 rec5 end5 cm5 s5_una s5_iss s5_nxt s5_max
      s5_win s5_res hs1_resend htup_cur
      (by
        have shape := sent_syn_fin_cold iR iM eR eM c_tup self6_cold built.plan syn_fin
          c.incarnation.send.max end1 now hs6_cold
        exact ⟨shape.1, shape.2.1, shape.2.2.1, shape.2.2.2.1⟩)
      ⟨rfl, rfl, rfl, rfl⟩ armShape
      hc1_shape hs7_shape
  have final_timer : c1.incarnation.timers.retransmit = c_tup.incarnation.timers.retransmit := by as_aux_lemma =>
    obtain ⟨tail_state, _, _, _, tail_timer, _⟩ :=
      tailShape
    have arm_timer : self6.incarnation.timers.retransmit = c_pre6.incarnation.timers.retransmit := by
      cases idle with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs6_op
        obtain rfl := ok_inj hs6_op
        rfl
      | true =>
        simp only [↓reduceIte] at hs6_op
        exact (arm_idle_spec iR iM eR eM c_pre6 self6 hs6_op).timers_retransmit
    rw [tail_state]
    change self7.incarnation.timers.retransmit = c_tup.incarnation.timers.retransmit
    rw [tail_timer, arm_timer]
    change self6_cold.incarnation.timers.retransmit = c_tup.incarnation.timers.retransmit
    rw [hs6_cold_f.1]
  have htimer (hrto : 1000 ≤ c.incarnation.rtt.rto.val) :
      c1.incarnation.rtt = c.incarnation.rtt ∧
      (c1.incarnation.timers.retransmit = c.incarnation.timers.retransmit ∨
        c1.incarnation.timers.retransmit.val = min (now.val + min c.incarnation.rtt.rto.val seq.FAR.val) U64.max) ∧
      (end1 ≠ built.plan.seq → c.incarnation.timers.retransmit = seq.FAR →
        c.ecn.timer_hold = false →
        c1.incarnation.timers.retransmit.val = min (now.val + min c.incarnation.rtt.rto.val seq.FAR.val) U64.max) ∧
      (c.ecn.timer_hold = true → c.timers.retransmit.val ≤ c1.timers.retransmit.val) ∧
      (c.incarnation.timers.retransmit ≠ seq.FAR →
          c.incarnation.timers.retransmit.val ≤ c1.incarnation.timers.retransmit.val) ∧
        (end1 ≠ built.plan.seq → built.plan.seq = c.incarnation.send.una →
          c.incarnation.send.una.val ≤ c.incarnation.send.max.val →
          (c.ecn.timer_hold = true → c.retrans.first_handoff = .Deferred →
            built.plan.seq.val < c.incarnation.send.max.val) →
          c1.incarnation.timers.retransmit ≠ seq.FAR →
          min (now.val + min c.incarnation.rtt.rto.val seq.FAR.val) U64.max ≤
            c1.incarnation.timers.retransmit.val) := by as_aux_lemma =>
    have stage := htup_all (by rw [s5_rtt]; exact hrto)
    have final_rtt : c1.incarnation.rtt = c.incarnation.rtt := by
      obtain ⟨tail_state, tail_shape, _⟩ :=
        tailShape
      have arm_rtt : self6.incarnation.rtt = c_pre6.incarnation.rtt := by
        cases idle with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs6_op
          obtain rfl := ok_inj hs6_op
          rfl
        | true =>
          simp only [↓reduceIte] at hs6_op
          exact (arm_idle_spec iR iM eR eM c_pre6 self6 hs6_op).rtt
      rw [tail_state, tail_shape]
      change self6.incarnation.rtt = c.incarnation.rtt
      rw [arm_rtt]
      change self6_cold.incarnation.rtt = c.incarnation.rtt
      rw [hs6_cold_f.1]
      exact (stage.1.2.2.2.2.2.1).trans s5_rtt
    refine ⟨final_rtt, ?_⟩
    have info := stage.2.1
    change (c_tup.incarnation.timers.retransmit = self5.incarnation.timers.retransmit ∨
      c_tup.incarnation.timers.retransmit.val = min (now.val + min self5.incarnation.rtt.rto.val seq.FAR.val) U64.max) ∧
      (end1 ≠ built.plan.seq → self5.incarnation.timers.retransmit = seq.FAR →
        self5.ecn.timer_hold = false →
        c_tup.incarnation.timers.retransmit.val = min (now.val + min self5.incarnation.rtt.rto.val seq.FAR.val) U64.max) ∧
      (self5.ecn.timer_hold = true → self5.timers.retransmit.val ≤ c_tup.timers.retransmit.val) ∧
      (self5.incarnation.timers.retransmit ≠ seq.FAR →
        self5.incarnation.timers.retransmit.val ≤ c_tup.incarnation.timers.retransmit.val) ∧
      (end1 ≠ built.plan.seq → built.plan.seq = self5.incarnation.send.una →
        self5.incarnation.send.una.val ≤ c.incarnation.send.max.val →
        (self5.ecn.timer_hold = true → self5.retrans.first_handoff = .Deferred →
          built.plan.seq.val < c.incarnation.send.max.val) →
        c_tup.incarnation.timers.retransmit ≠ seq.FAR →
        min (now.val + min self5.incarnation.rtt.rto.val seq.FAR.val) U64.max ≤
          c_tup.incarnation.timers.retransmit.val) at info
    rw [final_timer]
    have marker : self5.retrans.first_handoff = c.retrans.first_handoff := by
      rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
    have hold : self5.ecn.timer_hold = c.ecn.timer_hold := by
      rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
    have una5 : self5.incarnation.send.una = c.incarnation.send.una := by
      rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
    simpa only [s5_ret, s5_rtt, marker, hold, una5] using info
  have hcount (hrto : 1000 ≤ c.incarnation.rtt.rto.val) : c1.incarnation.send_cold.iw_sent = if built.plan.text > 0#u64 then
          if (c.incarnation.cold_mask &&& (conn.COLD_TX ||| conn.COLD_IW)) != 0#u8 then
            if (c.incarnation.cold_mask &&& conn.COLD_IW) != 0#u8
            then (TcpLayerTopTimersEmitSent.scIW c built.plan c.incarnation.send.max end1).iw_sent
            else c.incarnation.send_cold.iw_sent
          else c.incarnation.send_cold.iw_sent
        else c.incarnation.send_cold.iw_sent := by as_aux_lemma =>
    have tupleCount := (htup_all (by rw [s5_rtt]; exact hrto)).2.2
    have coldCount := (sent_syn_fin_cold iR iM eR eM c_tup self6_cold built.plan syn_fin
      c.incarnation.send.max end1 now hs6_cold).2.2.2.2
    have armCount : self6.incarnation.send_cold = c_pre6.incarnation.send_cold := armShape.2.2.2
    obtain ⟨tailState, tailShape, _⟩ := tailShape
    rw [tailState, tailShape, armCount]
    change self6_cold.incarnation.send_cold.iw_sent = _
    rw [coldCount]
    change c_tup.incarnation.send_cold.iw_sent = _ at tupleCount
    have mask5 : self5.incarnation.cold_mask = c.incarnation.cold_mask := by
      rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
    have count5 : self5.incarnation.send_cold.iw_sent = c.incarnation.send_cold.iw_sent := by
      rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq]
      exact hs1_cur.2.2.1
    have initial5 := scIW_count_congr self5 c built.plan c.incarnation.send.max end1 count5
    rw [mask5, count5, initial5] at tupleCount
    exact tupleCount.trans (iw_count_cold_guard c.incarnation.cold_mask
      c.incarnation.send_cold.iw_sent
      (TcpLayerTopTimersEmitSent.scIW c built.plan c.incarnation.send.max end1).iw_sent built.plan.text)
  have hestablished (hrto : 1000 ≤ c.incarnation.rtt.rto.val) (established : c1.incarnation.state = .Established) :
      c.incarnation.state = .Established ∧ c1.incarnation.send.fin = c.incarnation.send.fin := by as_aux_lemma =>
    have beforeArm := sent_pre6_bridge now pers1 end1 c.incarnation.send.max built.plan c_tup self6_cold self5
      (htup_all (by rw [s5_rtt]; exact hrto)).1 coldRetry hs6_cold_f
    have afterFlags : self5.incarnation.send.fin = self3.incarnation.send.fin := by rw [hs5_eq, hs4_eq]
    exact sent_established_finish hs3_established s5_st afterFlags beforeArm.1
      beforeArm.2.2.2.2.1 hs6_op armShape.2.1 tailShape.2.1 tailShape.1 established
  have hfinState (hrto : 1000 ≤ c.incarnation.rtt.rto.val)
      (synRecv : c.incarnation.state = .SynReceived)
      (finBit : (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true) :
      c1.incarnation.state = .FinWait1 := by as_aux_lemma =>
    have beforeArm := sent_pre6_bridge now pers1 end1 c.incarnation.send.max built.plan c_tup self6_cold self5
      (htup_all (by rw [s5_rtt]; exact hrto)).1 coldRetry hs6_cold_f
    rw [sent_finish_state s5_st beforeArm.1 hs6_op tailShape.2.1 tailShape.1]
    exact hs3_fin finBit synRecv
  refine ⟨⟨end1, hcur, htimer, hcount, hestablished, hfinState⟩, fun hnext_lt hmax_lt _hiss_una hiss_next hnext_max huna_max hrto hka_ms
    hut_ms hidle armed hpf hno_fin => ?_⟩
  as_aux_lemma =>
    have htup_all := htup_all (by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; exact hrto)
    obtain ⟨cp_st, cp_ao, cp_res, cp_kao, cp_snd, cp_rtt, cp_isn, cp_pr, cp_pa, cp_rst,
      cp_kms, cp_ums, cp_lh, cp_kaf, cp_os, cp_reo, cp_rxt, cp_tw, cp_ack, cp_id, cp_cm, cp_ret, cp_lka⟩ :=
      sent_pre6_bridge now pers1 end1 c.incarnation.send.max built.plan c_tup self6_cold self5 htup_all.1 coldRetry hs6_cold_f
    rcases hs3_reopen with sameReopen | ⟨beforeTw, afterTw⟩
    swap
    · have hs6_reopen : self6.reopen = c_pre6.reopen := by
        cases hIdle : idle
        · simp only [hIdle, Bool.false_eq_true, ↓reduceIte] at hs6_op
          rw [← ok_inj hs6_op]
        · simp only [hIdle, ↓reduceIte] at hs6_op
          exact (arm_idle_spec iR iM eR eM c_pre6 self6 hs6_op).reopen
      have htail := sent_tail_burst_eq now self6 self7 self8 c1 tc2 b_mt unsent_v hs7 hs8 h
      refine .ordinary (Or.inl ?_)
      rw [htail.1]
      exact probeAnsBit_clear_reopen c self6 beforeTw
        (by rw [hs6_reopen, cp_reo, s5_reo3]; exact afterTw)
    have s5_reo : self5.reopen = c.reopen := s5_reo3.trans sameReopen
    have hpa_disj : c_pre6.incarnation.probe_answered = c.incarnation.probe_answered ∨
        (c.incarnation.probe_answered = conn.Answered.Yes ∧ c_pre6.incarnation.probe_answered = conn.Answered.No) := by
      rcases cp_pa with h1 | ⟨h1, h2⟩
      · exact Or.inl (h1.trans s5_pa)
      · exact Or.inr ⟨s5_pa.symm.trans h1, h2⟩
    -- Step 7: tail (`more_text` / `owes := false`) leaves ALL burst fields unchanged!
    have htail_eq := sent_tail_burst_eq now self6 self7 self8 c1 tc2 b_mt unsent_v hs7 hs8 h
    -- First, check if `probe_answered` dropped (`Yes -> No`): if so, `L4` strictly drops!
    rcases hpa_disj with hpa_eq | ⟨hpa_yes, hpa_no⟩
    swap
    · have hs6_pa_reo := sent_pa_drop_idle iR iM eR eM idle c c_pre6 self6 hpa_no (cp_reo.trans s5_reo) hs6_op
      refine .ordinary (Or.inl ?_)
      rw [htail_eq.1]
      unfold probeAnsBit
      rw [hs6_pa_reo.1, hs6_pa_reo.2, hpa_yes]
      cases c.reopen.from_tw <;> decide
    have marker5 : self5.retrans.first_handoff = c.retrans.first_handoff := by
      rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
    have hold5 : self5.ecn.timer_hold = c.ecn.timer_hold := by
      rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
    have tupleHandoff := TcpLayerTopRowEmitRecords.tup_handoff iR iM eR eM self5 built.plan
      end1 c.incarnation.send.max now tc1 tup tupleRun
    have hc1_rt : c1.incarnation.retrans = c_pre6.incarnation.retrans := by
      obtain ⟨hc1_eq, hs7_e, _, _, _, _⟩ := sent_tail_shape self6 self7 self8 c1 tc2 b_mt unsent_v hs7 hs8 h
      have hs6_rt : self6.incarnation.retrans = c_pre6.incarnation.retrans := by
        cases idle
        · simp only [Bool.false_eq_true, ↓reduceIte] at hs6_op; obtain rfl := ok_inj hs6_op; rfl
        · simp only [↓reduceIte] at hs6_op; rw [TcpEffect.arm_idle_eq] at hs6_op; obtain rfl := ok_inj hs6_op; rfl
      rw [hc1_eq, hs7_e, hs6_rt]
    have probeClock := (TcpLayerTopRowEmitRecords.sent_probe_cases iR iM eR eM now c c1 built hsent_run).1
    rw [hc1_rt] at probeClock
    have userClock : SentUserClock c c_pre6 now :=
      sent_user_clock armed huna_max hpf.seq_le_max
        (by
          change c_pre6.incarnation.send.una = c.incarnation.send.una
          rw [cp_snd, s5_una])
        ((congrArg conn.Sending.iss cp_snd).trans s5_iss)
        ((congrArg conn.Sending.window cp_snd).trans s5_win) probeClock
        (by
          change c_pre6.incarnation.send.max.val = max end1.val c.incarnation.send.max.val
          rw [cp_snd, s5_max, hmax1_v])
        s5_una s5_ret hold5 marker5
        (s5_os.trans (by rw [hs2_eq, hs1_eq]))
        (fun deferred => marker5.symm.trans (tupleHandoff.1 (coldHandoff.symm.trans deferred)))
        (fun noGrowth => coldHandoff.trans ((tupleHandoff.2.2 noGrowth).trans marker5)) cp_os
    -- Otherwise `probe_answered` is unchanged. Check `self6` fields!
    obtain ⟨f_st, f_ao, f_res, f_kao, f_snd, f_isn, f_pa, f_rst, f_reo, f_sc, f_tw, f_ack, f_cm, f_ret, f_id⟩ :=
      sent_step6_idle iR iM eR eM now idle c self2 self3 self5 c_pre6 self6 built
        huna_max (by rw [cp_snd, s5_max, hmax1_v]; exact Nat.le_max_right _ _)
        hrto hka_ms hut_ms hidle hidle_iff hs2_idle hs3_st hpa_eq
        cp_st cp_ao cp_res cp_kao cp_snd cp_rtt cp_isn cp_pr cp_rst cp_kms cp_ums cp_lh cp_kaf userClock cp_reo
        cp_rxt cp_tw cp_ack cp_id cp_cm cp_ret cp_lka s5_st s5_kao s5_kaf s5_pr s5_iss s5_una
        s5_win s5_rtt s5_kms s5_ums
        (by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]) s5_ret s5_id s5_cm s5_lka hs6_op
        (by
          change self6_cold.settings.keep_alive_intvl_ms = c.settings.keep_alive_intvl_ms
          rw [hs6_cold_f.1]
          have kept : self5.settings = c.settings := by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
          exact congrArg (·.keep_alive_intvl_ms)
            ((sent_tup_settings iR iM eR eM self5 built.plan end1 c.incarnation.send.max now tc1 tup tupleRun).trans kept))
        (by
          obtain ⟨hho_c1, _⟩ := sent_halfOpen_retrans iR iM eR eM c c1 built now hsent_run hno_fin
          obtain ⟨hc1_eq, hs7_e, _, _, _, _⟩ := sent_tail_shape self6 self7 self8 c1 tc2 b_mt unsent_v hs7 hs8 h
          have hs6_eq : self6.incarnation.state = c_pre6.incarnation.state ∧
              self6.incarnation.opened = c_pre6.incarnation.opened ∧
              self6.incarnation.send.fin = c_pre6.incarnation.send.fin := by
            cases idle
            · simp only [Bool.false_eq_true, ↓reduceIte] at hs6_op; obtain rfl := ok_inj hs6_op; exact ⟨rfl, rfl, rfl⟩
            · simp only [↓reduceIte] at hs6_op; rw [TcpEffect.arm_idle_eq] at hs6_op; obtain rfl := ok_inj hs6_op; exact ⟨rfl, rfl, rfl⟩
          have hc1_ho : TcpEffect.halfOpenPassive c1 = TcpEffect.halfOpenPassive c_pre6 := by
            unfold TcpEffect.halfOpenPassive TcpEffect.inSynReceived
              TcpLayerReturnsToListen.returnsToListen TcpLayerReturnsToListen.openedPassive
              TcpLayerReturnsToListen.noFin
            rw [hc1_eq, hs7_e, hs6_eq.1, hs6_eq.2.1, hs6_eq.2.2]
          exact hc1_ho.symm.trans hho_c1)
        (by
          obtain ⟨_, hrt_c1⟩ := sent_halfOpen_retrans iR iM eR eM c c1 built now hsent_run hno_fin
          rwa [hc1_rt] at hrt_c1)
        (by
          have htm_tup := htup_all.2.1.1
          have hpre_tm : c_pre6.incarnation.timers.retransmit = c_tup.incarnation.timers.retransmit := by
            change self6_cold.incarnation.timers.retransmit = _
            rw [hs6_cold_f.1]
          rw [hpre_tm]
          rw [s5_ret, s5_rtt] at htm_tup
          exact htm_tup)
    have armedFar : self6.incarnation.tw_at_far = c_pre6.incarnation.tw_at_far := by
      cases idle
      · simp only [Bool.false_eq_true, ↓reduceIte] at hs6_op
        rw [← ok_inj hs6_op]
      · simp only [↓reduceIte] at hs6_op
        rw [TcpEffect.arm_idle_eq] at hs6_op
        obtain rfl := ok_inj hs6_op
        rfl
    have finalFar : self6.incarnation.tw_at_far = c.incarnation.tw_at_far := by
      rw [armedFar]
      change self6_cold.incarnation.tw_at_far = c.incarnation.tw_at_far
      rw [hs6_cold_f.1]
      change c_tup.incarnation.tw_at_far = c.incarnation.tw_at_far
      have fields := htup_all.1
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, tupleFar⟩, _⟩ := fields
      rw [tupleFar, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
    exact sent_final_progress now c self6 c1 built next1 max1 end1 syn_fin rfl
      hnext_lt hmax_lt hiss_next hnext_max hidle hpf htail_eq f_pa f_cm
      (f_tw.trans s5_tw) (f_reo.trans s5_reo) finalFar (by rw [f_st, s5_st]; exact hs3_st) f_ret
      (fun before => by
        rw [f_snd, s5_una, s5_nxt, hnext1_v]
        split
        · exact before
        · exact before.trans_le (Nat.le_max_right _ _))
      f_id
      (fun hne => ⟨f_ao.trans (hs5_ack_t hne).1, f_ack.trans (hs5_ack_t hne).2⟩)
      (fun h0 => ⟨f_ao.trans (hs5_ack_f h0).1, f_ack.trans (hs5_ack_f h0).2.1⟩)
      (f_rst.trans s5_rst) (f_isn.trans s5_isn) (by rw [f_snd, s5_iss])
      (by rw [f_snd, s5_max]) (by rw [f_snd, s5_nxt]) hmax1_v hnext1_v hend1_v
      (by unfold SendResendFrame at hs1_resend ⊢
          rw [f_res, f_sc, s5_res, s5_rxt]; exact hs1_resend)
      (by rw [f_kao, s5_kao]; exact hs2_ka)
      (fun hon hka => by rw [f_kao, s5_kao]; exact ((hs2_idle hon).1.1 hka).1)

open Classical in
/-- `output.Conn.sent` writes `last_keep_alive` only for a keep-alive while the idle timers run
(`alive.rs::idle_sent`): the send time then, else the row's value. -/
theorem sent_last_keep_alive {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (h : output.Conn.sent iR iM eR eM c built now = ok c1)
    (hrto : 1000 ≤ c.incarnation.rtt.rto.val) :
    c1.incarnation.last_keep_alive =
      if c.incarnation.idle = .On ∧ (built.plan.seq.val < c.incarnation.send.una.val ∧
        built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8) then now
      else c.incarnation.last_keep_alive := by
  apply sent_walk_prefix iR iM eR eM now c c1 built h
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tup
    hs1_eq hs2_eq hs3_eq hs4_eq hs5_eq _ _ _ _ _ _ hs2_lka _ _ _ _ _ _ _ _ _ _ tupleRun remainder _
  have hrto5 : 1000 ≤ self5.incarnation.rtt.rto.val := by
    rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; exact hrto
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htl⟩ :=
    (sent_tup_facts_with_timer iR iM eR eM self5 built.plan end1 c.incarnation.send.max now tc1 hrto5
      tup tupleRun).1
  unfold sentAfterTuple at remainder
  obtain ⟨self6_cold, hs6_cold, h⟩ := bind_ok_inv remainder
  obtain ⟨unsent_v, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨pers1, tc2⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨self6, hs6, h⟩ := bind_ok_inv h
  obtain ⟨self7, hs7, h⟩ := bind_ok_inv h
  obtain ⟨⟨self8, b_mt⟩, hs8, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  let c_tup := tupToConn tup
  have hcold_lka : self6_cold.incarnation.last_keep_alive = c_tup.incarnation.last_keep_alive := by
    split at hs6_cold
    · split at hs6_cold
      · split at hs6_cold
        · rw [(sent_cold_fields iR iM eR eM c_tup self6_cold built.plan c.incarnation.send.max end1 now
            hs6_cold).1]
        · obtain rfl := ok_inj hs6_cold; rfl
      · obtain rfl := ok_inj hs6_cold; rfl
    · obtain rfl := ok_inj hs6_cold; rfl
  let c_pre6 : conn.Conn B E :=
    { self6_cold with incarnation.timers := { self6_cold.incarnation.timers with persist := pers1 } }
  have hs6_op : (if idle = true then alive.Conn.arm_idle iR iM eR eM c_pre6 else ok c_pre6) = ok self6 := hs6
  have h6_lka : self6.incarnation.last_keep_alive = self6_cold.incarnation.last_keep_alive := by
    cases idle with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs6_op
      rw [← ok_inj hs6_op]
    | true =>
      simp only [↓reduceIte] at hs6_op
      obtain ⟨_, _, _, _, actual, _⟩ := TcpLayerTopHandshakeConnSpecs.arm_idle_spec iR iM eR eM c_pre6
      rw [ok_inj (hs6_op.symm.trans actual)]
  obtain ⟨hc1, hs7e, _⟩ := sent_tail_shape self6 self7 self8 c1 tc2 b_mt unsent_v hs7 hs8 h
  have e1 : c1.incarnation.last_keep_alive = self6.incarnation.last_keep_alive := by rw [hc1, hs7e]
  calc c1.incarnation.last_keep_alive = self6.incarnation.last_keep_alive := e1
    _ = self6_cold.incarnation.last_keep_alive := h6_lka
    _ = self5.incarnation.last_keep_alive := hcold_lka.trans htl
    _ = self2.incarnation.last_keep_alive := by rw [hs5_eq, hs4_eq, hs3_eq]
    _ = _ := hs2_lka

/-- `output.Conn.sent` leaves a keep-alive owed only when it was owed before and the segment is
not a keep-alive going while the idle timers run (`alive.rs::idle_sent` clears it then). -/
theorem sent_keep_alive_owed {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (h : output.Conn.sent iR iM eR eM c built now = ok c1)
    (hrto : 1000 ≤ c.incarnation.rtt.rto.val)
    (howed : c1.incarnation.keep_alive_owed = .Owed) :
    c.incarnation.keep_alive_owed = .Owed ∧
      ¬ (c.incarnation.idle = .On ∧ (built.plan.seq.val < c.incarnation.send.una.val ∧
        built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8)) := by
  revert howed
  apply sent_walk_prefix iR iM eR eM now c c1 built h
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tup
    hs1_eq hs2_eq hs3_eq hs4_eq hs5_eq _ _ _ _ hs2_ka hs2_idle _ _ _ _ _ _ _ _ _ _ _ tupleRun remainder _
  have hrto5 : 1000 ≤ self5.incarnation.rtt.rto.val := by
    rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; exact hrto
  obtain ⟨_, _, _, hto, _⟩ :=
    (sent_tup_facts_with_timer iR iM eR eM self5 built.plan end1 c.incarnation.send.max now tc1 hrto5
      tup tupleRun).1
  unfold sentAfterTuple at remainder
  obtain ⟨self6_cold, hs6_cold, h⟩ := bind_ok_inv remainder
  obtain ⟨unsent_v, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨pers1, tc2⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨self6, hs6, h⟩ := bind_ok_inv h
  obtain ⟨self7, hs7, h⟩ := bind_ok_inv h
  obtain ⟨⟨self8, b_mt⟩, hs8, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  let c_tup := tupToConn tup
  have hcold_owed : self6_cold.incarnation.keep_alive_owed = c_tup.incarnation.keep_alive_owed := by
    split at hs6_cold
    · split at hs6_cold
      · split at hs6_cold
        · rw [(sent_cold_fields iR iM eR eM c_tup self6_cold built.plan c.incarnation.send.max end1 now
            hs6_cold).1]
        · obtain rfl := ok_inj hs6_cold; rfl
      · obtain rfl := ok_inj hs6_cold; rfl
    · obtain rfl := ok_inj hs6_cold; rfl
  let c_pre6 : conn.Conn B E :=
    { self6_cold with incarnation.timers := { self6_cold.incarnation.timers with persist := pers1 } }
  have hs6_op : (if idle = true then alive.Conn.arm_idle iR iM eR eM c_pre6 else ok c_pre6) = ok self6 := hs6
  have h6_owed : self6.incarnation.keep_alive_owed = self6_cold.incarnation.keep_alive_owed := by
    cases idle with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs6_op
      rw [← ok_inj hs6_op]
    | true =>
      simp only [↓reduceIte] at hs6_op
      obtain ⟨_, _, _, _, actual, _⟩ := TcpLayerTopHandshakeConnSpecs.arm_idle_spec iR iM eR eM c_pre6
      rw [ok_inj (hs6_op.symm.trans actual)]
  obtain ⟨hc1, hs7e, _⟩ := sent_tail_shape self6 self7 self8 c1 tc2 b_mt unsent_v hs7 hs8 h
  have e1 : c1.incarnation.keep_alive_owed = self6.incarnation.keep_alive_owed := by rw [hc1, hs7e]
  have chain : c1.incarnation.keep_alive_owed = self2.incarnation.keep_alive_owed := by
    rw [e1, h6_owed, hcold_owed]
    exact hto.trans (by rw [hs5_eq, hs4_eq, hs3_eq])
  intro howed
  have e2 : self2.incarnation.keep_alive_owed = .Owed := chain.symm.trans howed
  rcases hs2_ka with same | ⟨_, cleared⟩
  · refine ⟨same.symm.trans e2, ?_⟩
    rintro ⟨hon, hka⟩
    have hno := ((hs2_idle hon).1.1 hka).1
    rw [e2] at hno
    cases hno
  · rw [e2] at cleared
    cases cleared

/-- A send after which the first unacknowledged segment is still owed again (`resend =
First`): it was owed before, the segment sent was an empty ACK (`Conn::resend_waits`, so
`Conn::resent` did not run), and HighRxt is as it was. -/
private theorem sent_first_frame {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (h : output.Conn.sent iR iM eR eM c built now = ok c1)
    (hrto : 1000 ≤ c.incarnation.rtt.rto.val) :
    (c1.incarnation.resend = .First →
      c.incarnation.resend = .First ∧ c1.incarnation.send_cold.rxt = c.incarnation.send_cold.rxt ∧
      built.plan.flags = arrive.ACK ∧ built.plan.text = 0#u64) ∧
    (built.plan.text = 0#u64 → output.Conn.resend_waits iR iM eR eM c built.plan = ok true →
      c.incarnation.resend = .First → c1.incarnation.resend = .First) := by
  apply sent_walk_prefix iR iM eR eM now c c1 built h
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tup
    hs1_eq hs2_eq hs3_eq hs4_eq hs5_eq hs1_no hs1_resend hs1_cur hidle_iff hs2_ka hs2_idle _hs2_lka
    hs3_st hs3_reopen hs3_established hs3_fin hend1_v hend1_ne hnext1_v hmax1_v hs5_ack_t hs5_ack_f tupleRun remainder _hs1cold
  let syn_fin := built.plan.flags &&& (arrive.SYN ||| arrive.FIN)
  have htup_cur := sent_tup_cursor iR iM eR eM self5 built.plan end1 c.incarnation.send.max now tc1 tup tupleRun
  have htup_all := fun hrto5 =>
    sent_tup_facts_with_timer iR iM eR eM self5 built.plan end1 c.incarnation.send.max now tc1 hrto5 tup tupleRun
  unfold sentAfterTuple at remainder
  obtain ⟨self6_cold, hs6_cold, h⟩ := bind_ok_inv remainder
  obtain ⟨unsent_v, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨pers1, tc2⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨self6, hs6, h⟩ := bind_ok_inv h
  obtain ⟨self7, hs7, h⟩ := bind_ok_inv h
  obtain ⟨⟨self8, b_mt⟩, hs8, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  let c_tup := tupToConn tup
  have hs6_cold_f : self6_cold = { c_tup with
        incarnation.cold_mask := self6_cold.incarnation.cold_mask,
        incarnation.probe_answered := self6_cold.incarnation.probe_answered, incarnation.retrans := self6_cold.incarnation.retrans,
        incarnation.ecn := self6_cold.incarnation.ecn, incarnation.send_cold := self6_cold.incarnation.send_cold } ∧
      self6_cold.incarnation.send_cold.rxt = c_tup.incarnation.send_cold.rxt ∧
      (self6_cold.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c_tup.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (self6_cold.incarnation.probe_answered = c_tup.incarnation.probe_answered ∨
        (c_tup.incarnation.probe_answered = conn.Answered.Yes ∧ self6_cold.incarnation.probe_answered = conn.Answered.No)) := by as_aux_lemma =>
    split at hs6_cold
    · split at hs6_cold
      · split at hs6_cold
        · obtain ⟨shape, rxt, mask, probe, _, _⟩ := sent_cold_fields iR iM eR eM c_tup
            self6_cold built.plan c.incarnation.send.max end1 now hs6_cold
          exact ⟨shape, rxt, mask, probe⟩
        · obtain rfl := ok_inj hs6_cold; exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
      · obtain rfl := ok_inj hs6_cold; exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
    · obtain rfl := ok_inj hs6_cold; exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
  let c_pre6 : conn.Conn B E := { self6_cold with incarnation.timers := { self6_cold.incarnation.timers with persist := pers1 } }
  have hs6_op : (if idle = true then alive.Conn.arm_idle iR iM eR eM c_pre6 else ok c_pre6) = ok self6 := hs6
  have hs5_core := sent_selected_fields c self1 self2 self3 self4 self5 next1 max1 _ _
    hs1_eq hs2_eq hs3_eq hs4_eq hs5_eq
  obtain ⟨s5_st, s5_res, s5_rxt, s5_kao, s5_kaf, s5_os, s5_pr, s5_iss, s5_una, s5_nxt, s5_max, s5_win,
    s5_rtt, s5_isn, s5_pa, s5_rst, s5_kms, s5_ums, -, s5_reo3, s5_tw, s5_ret, s5_id, s5_cm, s5_lka⟩ := hs5_core
  have tailShape := sent_tail_shape self6 self7 self8 c1 tc2 b_mt unsent_v hs7 hs8 h
  have armShape := sent_arm_idle_keep iR iM eR eM idle c_pre6 self6 hs6_op
  obtain ⟨hc1_shape, hs7_shape, _⟩ := tailShape
  obtain ⟨-, -, a_res, a_sc⟩ := armShape
  obtain ⟨-, -, tp_res, -, -⟩ := htup_cur
  have tupRxt := (htup_all (by rw [s5_rtt]; exact hrto)).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, t_rxt, _⟩ := tupRxt
  have c1_res : c1.incarnation.resend = self1.incarnation.resend := by
    rw [hc1_shape, hs7_shape]
    change self6.incarnation.resend = self1.incarnation.resend
    rw [a_res]
    change self6_cold.incarnation.resend = self1.incarnation.resend
    rw [hs6_cold_f.1]
    exact tp_res.trans s5_res
  have c1_rxt : c1.incarnation.send_cold.rxt = self1.incarnation.send_cold.rxt := by
    rw [hc1_shape, hs7_shape]
    change self6.incarnation.send_cold.rxt = self1.incarnation.send_cold.rxt
    rw [a_sc]
    change self6_cold.incarnation.send_cold.rxt = self1.incarnation.send_cold.rxt
    rw [hs6_cold_f.2.1]
    exact t_rxt.trans s5_rxt
  refine ⟨?_, fun text waits first => c1_res.trans (hs1_no.2 text waits first)⟩
  intro hf
  rw [c1_res] at hf
  rw [c1_rxt]
  rcases hs1_resend with ⟨kept, rxt, -, ack, t0⟩ | ⟨hno, hfirst, hlost, -⟩
  · exact ⟨kept ▸ hf, rxt, ack, t0⟩
  · exfalso
    cases hc : c.incarnation.resend with
    | No => rw [hno hc] at hf; cases hf
    | First => rw [hfirst hc] at hf; cases hf
    | Lost =>
      rcases hlost hc with h0 | ⟨h0, -⟩ <;> rw [h0] at hf <;> cases hf

theorem sent_first_kept {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM c built now = ok c1)
    (rto : 1000 ≤ c.incarnation.rtt.rto.val) :
    c1.incarnation.resend = .First →
      c.incarnation.resend = .First ∧ c1.incarnation.send_cold.rxt = c.incarnation.send_cold.rxt ∧
      built.plan.flags = arrive.ACK ∧ built.plan.text = 0#u64 :=
  (sent_first_frame iR iM eR eM now c c1 built run rto).1

/-- Sending an empty segment under the native wait guard keeps the first retransmission owed. -/
theorem sent_keeps_first {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM c built now = ok c1)
    (rto : 1000 ≤ c.incarnation.rtt.rto.val)
    (text : built.plan.text = 0#u64)
    (waits : output.Conn.resend_waits iR iM eR eM c built.plan = ok true)
    (first : c.incarnation.resend = .First) :
    c1.incarnation.resend = .First :=
  (sent_first_frame iR iM eR eM now c c1 built run rto).2 text waits first

/-- A pure owed ACK leaves the first fast retransmission pending. -/
theorem sent_owed_ack_keeps_first_fast {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row after : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM row built now = ok after)
    (rto : 1000 ≤ row.incarnation.rtt.rto.val)
    (state : row.incarnation.state = .Established ∨ row.incarnation.state = .FinWait1 ∨
      row.incarnation.state = .FinWait2 ∨ row.incarnation.state = .CloseWait ∨
      row.incarnation.state = .Closing ∨ row.incarnation.state = .LastAck)
    (fast : row.incarnation.congestion.recovery = .Fast)
    (first : row.incarnation.resend = .First)
    (text : built.plan.text = 0#u64) (ack : built.plan.flags = arrive.ACK)
    (sequence : built.plan.seq = TcpEffect.emptySeqOf row.incarnation.send) (owed : row.incarnation.ack_owed = true) :
    after.incarnation.resend = .First :=
  sent_keeps_first iR iM eR eM now row after built run rto text
    (resend_waits_first_fast iR iM eR eM row built.plan state fast first ack sequence owed) first

/-- HighRxt after a send: the end of the resent text when a resend with text went below
SND.MAX, and kept otherwise. -/
theorem sent_rxt_frame {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (h : output.Conn.sent iR iM eR eM c built now = ok c1)
    (hrto : 1000 ≤ c.incarnation.rtt.rto.val) :
    (c1.incarnation.send_cold.rxt = c.incarnation.send_cold.rxt ∧
        (built.plan.text = 0#u64 ∨ c.incarnation.send.max.val ≤ built.plan.seq.val ∨
          c.incarnation.resend = .No)) ∨
      (c1.incarnation.send_cold.rxt.val = built.plan.seq.val + built.plan.text.val ∧
        built.plan.seq.val < c.incarnation.send.max.val ∧ built.plan.text ≠ 0#u64 ∧
        c.incarnation.resend ≠ .No) := by
  apply sent_walk_prefix iR iM eR eM now c c1 built h
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tup
    hs1_eq hs2_eq hs3_eq hs4_eq hs5_eq hs1_no hs1_resend hs1_cur hidle_iff hs2_ka hs2_idle _hs2_lka
    hs3_st hs3_reopen hs3_established hs3_fin hend1_v hend1_ne hnext1_v hmax1_v hs5_ack_t hs5_ack_f tupleRun remainder _hs1cold
  let syn_fin := built.plan.flags &&& (arrive.SYN ||| arrive.FIN)
  have htup_cur := sent_tup_cursor iR iM eR eM self5 built.plan end1 c.incarnation.send.max now tc1 tup tupleRun
  have htup_all := fun hrto5 =>
    sent_tup_facts_with_timer iR iM eR eM self5 built.plan end1 c.incarnation.send.max now tc1 hrto5 tup tupleRun
  unfold sentAfterTuple at remainder
  obtain ⟨self6_cold, hs6_cold, h⟩ := bind_ok_inv remainder
  obtain ⟨unsent_v, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨pers1, tc2⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨self6, hs6, h⟩ := bind_ok_inv h
  obtain ⟨self7, hs7, h⟩ := bind_ok_inv h
  obtain ⟨⟨self8, b_mt⟩, hs8, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  let c_tup := tupToConn tup
  have hs6_cold_f : self6_cold = { c_tup with
        incarnation.cold_mask := self6_cold.incarnation.cold_mask,
        incarnation.probe_answered := self6_cold.incarnation.probe_answered, incarnation.retrans := self6_cold.incarnation.retrans,
        incarnation.ecn := self6_cold.incarnation.ecn, incarnation.send_cold := self6_cold.incarnation.send_cold } ∧
      self6_cold.incarnation.send_cold.rxt = c_tup.incarnation.send_cold.rxt ∧
      (self6_cold.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c_tup.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (self6_cold.incarnation.probe_answered = c_tup.incarnation.probe_answered ∨
        (c_tup.incarnation.probe_answered = conn.Answered.Yes ∧ self6_cold.incarnation.probe_answered = conn.Answered.No)) := by as_aux_lemma =>
    split at hs6_cold
    · split at hs6_cold
      · split at hs6_cold
        · obtain ⟨shape, rxt, mask, probe, _, _⟩ := sent_cold_fields iR iM eR eM c_tup
            self6_cold built.plan c.incarnation.send.max end1 now hs6_cold
          exact ⟨shape, rxt, mask, probe⟩
        · obtain rfl := ok_inj hs6_cold; exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
      · obtain rfl := ok_inj hs6_cold; exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
    · obtain rfl := ok_inj hs6_cold; exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
  let c_pre6 : conn.Conn B E := { self6_cold with incarnation.timers := { self6_cold.incarnation.timers with persist := pers1 } }
  have hs6_op : (if idle = true then alive.Conn.arm_idle iR iM eR eM c_pre6 else ok c_pre6) = ok self6 := hs6
  have hs5_core := sent_selected_fields c self1 self2 self3 self4 self5 next1 max1 _ _
    hs1_eq hs2_eq hs3_eq hs4_eq hs5_eq
  obtain ⟨s5_st, s5_res, s5_rxt, s5_kao, s5_kaf, s5_os, s5_pr, s5_iss, s5_una, s5_nxt, s5_max, s5_win,
    s5_rtt, s5_isn, s5_pa, s5_rst, s5_kms, s5_ums, -, s5_reo3, s5_tw, s5_ret, s5_id, s5_cm, s5_lka⟩ := hs5_core
  have tailShape := sent_tail_shape self6 self7 self8 c1 tc2 b_mt unsent_v hs7 hs8 h
  have armShape := sent_arm_idle_keep iR iM eR eM idle c_pre6 self6 hs6_op
  obtain ⟨hc1_shape, hs7_shape, _⟩ := tailShape
  obtain ⟨-, -, a_res, a_sc⟩ := armShape
  obtain ⟨-, -, tp_res, -, -⟩ := htup_cur
  have tupRxt := (htup_all (by rw [s5_rtt]; exact hrto)).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, t_rxt, _⟩ := tupRxt
  have c1_res : c1.incarnation.resend = self1.incarnation.resend := by
    rw [hc1_shape, hs7_shape]
    change self6.incarnation.resend = self1.incarnation.resend
    rw [a_res]
    change self6_cold.incarnation.resend = self1.incarnation.resend
    rw [hs6_cold_f.1]
    exact tp_res.trans s5_res
  have c1_rxt : c1.incarnation.send_cold.rxt = self1.incarnation.send_cold.rxt := by
    rw [hc1_shape, hs7_shape]
    change self6.incarnation.send_cold.rxt = self1.incarnation.send_cold.rxt
    rw [a_sc]
    change self6_cold.incarnation.send_cold.rxt = self1.incarnation.send_cold.rxt
    rw [hs6_cold_f.2.1]
    exact t_rxt.trans s5_rxt
  rcases hs1_resend with ⟨_, rxt, -, -, t0⟩ | ⟨-, -, -, hr⟩
  · exact Or.inl ⟨c1_rxt.trans rxt, Or.inl t0⟩
  · rcases hr with ⟨e, why⟩ | ⟨v, sl, t, n⟩
    · exact Or.inl ⟨c1_rxt.trans e, why⟩
    · exact Or.inr ⟨by rw [c1_rxt]; exact v, sl, t, n⟩

#print axioms sent_first_kept
#print axioms sent_keeps_first
#print axioms sent_owed_ack_keeps_first_fast

end TcpLayerTopTimersBurstSent
