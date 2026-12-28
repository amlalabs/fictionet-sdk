import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk.Prefix
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Effect.Output.SentProbeMs

/-! # The cursor, the retransmission timer, the count and the state after `Conn::sent` -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersBurst

open TcpLayerScoreboard (ok_inj)
set_option autoImplicit false

namespace TcpLayerTopTimersBurstSent

/-- The first probe of a closed window went, with nothing outstanding after it and no ECN hold on
the timer: `Conn::sent_probe` stops the retransmission timer (`first && !timer_hold`). -/
structure SentStopsTimer {B E : Type} (before : conn.Conn B E) (plan : output.Plan)
    (after : conn.Conn B E) : Prop where
  max_eq : after.incarnation.send.max = before.incarnation.send.una
  window : before.incarnation.send.window = 0#u64
  below_una : plan.seq < before.incarnation.send.una
  first : before.incarnation.retrans.probe_ms = 0#u64
  unheld : before.incarnation.ecn.timer_hold = false
  stopped : after.incarnation.timers.retransmit = seq.FAR

private theorem le_far (deadline : U64) : deadline.val ≤ seq.FAR.val := by
  rw [seq.FAR_val]
  scalar_tac

/-- What `output.Conn.sent` leaves in the sender cursor, the retransmission timer, the
initial-window count and the state. The timer is kept, set to the RTO, or stopped by the first
probe of a closed window (`SentStopsTimer`). -/
theorem sent_walk {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (h : output.Conn.sent iR iM eR eM c built now = ok c1) :
    (∃ endSeq : U64, SentCursor c built.plan c1 endSeq ∧
      (1000 ≤ c.incarnation.rtt.rto.val → c1.incarnation.rtt = c.incarnation.rtt ∧
        (c1.incarnation.timers.retransmit = c.incarnation.timers.retransmit ∨
          c1.incarnation.timers.retransmit.val = min (now.val + min c.incarnation.rtt.rto.val seq.FAR.val) U64.max ∨
          SentStopsTimer c built.plan c1) ∧
        (endSeq ≠ built.plan.seq → c.incarnation.timers.retransmit = seq.FAR →
          c.ecn.timer_hold = false →
          c1.incarnation.timers.retransmit.val = min (now.val + min c.incarnation.rtt.rto.val seq.FAR.val) U64.max ∨
            SentStopsTimer c built.plan c1) ∧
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
        c1.incarnation.state = .FinWait1)) := by
  apply sent_walk_prefix iR iM eR eM now c c1 built h
  intro self1 self2 self3 self4 self5 self6 self7 idle tc1 tc2 end1 next1 max1
    shape1 shape2 shape3 shape4 shape5 hs1_no hs1_resend hs1_cur _ _ _ _ _ _ established finState
    end_v end_ne next_v max_v _ _ retransRun controlRun tailRun _
  have tailFrame := sent_tail_frame tailRun
  have controlFrame := sent_control_frame controlRun
  have textFrame := sent_retrans_frame retransRun
  obtain ⟨_, s5_res, _, _, _, _, _, s5_iss, s5_una, s5_nxt, s5_max, s5_win, s5_rtt, _, _, _, _, _, _,
    _, _, s5_ret, _, _, _⟩ := sent_selected_fields c self1 self2 self3 self4 self5 next1 max1 _ _
      shape1 shape2 shape3 shape4 shape5
  have mask5 : self5.incarnation.cold_mask = c.incarnation.cold_mask := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have retrans5 : self5.incarnation.retrans = c.incarnation.retrans := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have hold5 : self5.incarnation.ecn.timer_hold = c.incarnation.ecn.timer_hold := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have send7 : self7.incarnation.send = self5.incarnation.send := by
    rw [controlFrame, textFrame]
  have state1 : c1.incarnation.state = self3.incarnation.state := by
    rw [tailFrame, controlFrame, textFrame, shape5, shape4]
  refine ⟨end1, ?_, fun rto => ⟨?_, ?_⟩, fun _ => ?_, fun _ est => ?_, fun _ recv fin => ?_⟩
  · exact sent_cursor_assemble c self1 self5 self6 self7 c1 built.plan end1 next1 max1 end_v end_ne
      next_v max_v hs1_no.1 (by rw [shape5, shape4, shape3, shape2]; exact hs1_cur.1)
      (by rw [shape5, shape4, shape3, shape2]; exact hs1_cur.2.1)
      mask5 s5_una s5_iss s5_nxt s5_max s5_win s5_res hs1_resend retransRun controlRun tailRun
  · rw [tailFrame, controlFrame, textFrame]
    exact s5_rtt
  · obtain ⟨_, chosen, arms, held, grows, head⟩ :=
      sent_retrans_deadline (by rw [s5_rtt]; exact rto) retransRun
    change self5.incarnation.ecn.timer_hold = true →
      self5.incarnation.timers.retransmit.val ≤ self6.incarnation.timers.retransmit.val at held
    change _ → _ → self5.incarnation.ecn.timer_hold = false → _ at arms
    change _ → _ → _ → (self5.incarnation.ecn.timer_hold = true →
      self5.incarnation.retrans.first_handoff = _ → _) → _ → _ at head
    simp only [s5_ret, s5_rtt, s5_una, retrans5, hold5] at chosen arms held grows head
    have deadline7 : self7.incarnation.timers.retransmit = self6.incarnation.timers.retransmit := by
      rw [controlFrame]
    rcases sent_tail_retransmit tailRun with kept | ⟨maxUna, closed, below, first, unheld, stopped⟩
    · rw [deadline7] at kept
      change _ ∧ _ ∧ (c.incarnation.ecn.timer_hold = true →
        c.incarnation.timers.retransmit.val ≤ c1.incarnation.timers.retransmit.val) ∧ _
      rw [kept]
      exact ⟨chosen.imp_right .inl, fun a b d => .inl (arms a b d), held, grows, head⟩
    · have stops : SentStopsTimer c built.plan c1 := by
        have probeMs : self7.incarnation.retrans.probe_ms = c.incarnation.retrans.probe_ms :=
          (TcpEffect.sentSynFinCold_probe_ms controlRun).trans
            ((TcpEffect.sentRetrans_probe_ms retransRun).trans (congrArg (·.probe_ms) retrans5))
        have hold7 : self7.incarnation.ecn.timer_hold = c.incarnation.ecn.timer_hold :=
          (sent_control_kept controlRun).2.2.2.2.trans ((sent_retrans_hold retransRun).trans hold5)
        refine ⟨?_, ?_, ?_, probeMs.symm.trans first, hold7.symm.trans unheld, stopped⟩
        · rw [tailFrame]
          exact maxUna.trans ((congrArg (·.una) send7).trans s5_una)
        · exact ((congrArg (·.window) send7).trans s5_win).symm.trans closed
        · rw [← s5_una, ← send7]; exact below
      refine ⟨.inr (.inr stops), fun _ _ _ => .inr stops, fun _ => ?_, fun _ => ?_,
        fun _ _ _ _ armed => absurd stopped armed⟩
      · change c.incarnation.timers.retransmit.val ≤ c1.incarnation.timers.retransmit.val
        rw [stopped]; exact le_far _
      · rw [stopped]; exact le_far _
  · have count := (sent_retrans_cold_fields retransRun).2.2.2
    have controlCount := (sent_syn_fin_cold iR iM eR eM self6 self7 built.plan _ end1 now
      controlRun).2.2.2.2
    change self7.incarnation.send_cold.iw_sent = self6.incarnation.send_cold.iw_sent at controlCount
    have count5 : self5.incarnation.send_cold.iw_sent = c.incarnation.send_cold.iw_sent := by
      rw [shape5, shape4, shape3, shape2]
      exact hs1_cur.2.2.1
    rw [mask5, count5, scIW_count_congr self5 c built.plan c.incarnation.send.max end1 count5] at count
    have tailCount : c1.incarnation.send_cold = self7.incarnation.send_cold := by rw [tailFrame]
    rw [tailCount, controlCount]
    exact count.trans (iw_count_cold_guard _ _ _ _)
  · obtain ⟨before, fin⟩ := established (state1.symm.trans est)
    refine ⟨before, Eq.trans ?_ fin⟩
    rw [tailFrame, controlFrame, textFrame, shape5, shape4]
  · rw [state1]
    exact finState fin recv

#print axioms sent_walk

end TcpLayerTopTimersBurstSent
