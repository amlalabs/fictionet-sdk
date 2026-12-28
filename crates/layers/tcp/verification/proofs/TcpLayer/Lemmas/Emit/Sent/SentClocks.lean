import TcpLayer.Effect.Output.Sent.ArmHandoff
import TcpLayer.Effect.Output.SentProbeMs
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tail
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk.Prefix
import TcpLayer.Lemmas.Timers.Tick.Row.WaitsAgree

/-! # `Conn::sent` on its clocks, in terms of the row before

`sent_clocks` states what one run of `Conn::sent` writes to the wire clock, the retry clock and
count, the R1 mark and the clock of a segment sent again. The row `mid` stands before the last step of
`sent`, which writes these clocks only on the probe of a closed window (`Conn::sent_probe`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersBurstSent
open TcpLayerTopTimersTickRow (SegmentWaits)

set_option autoImplicit false

namespace TcpLayerTopEmitSentClocks

variable {B E : Type}

open Classical in
/-- The clocks after `Conn::sent` put `plan`, which ends at `end1`, on the wire at `now`. -/
structure SentClocks (old : conn.Conn B E) (plan : output.Plan) (now end1 : U64)
    (mid sent : conn.Conn B E) : Prop where
  end_val : end1.val = plan.seq.val + plan.text.val +
    (if ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8 then 1 else 0) +
    (if ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8 then 1 else 0)
  end_ne : end1 ≠ plan.seq ↔
    0 < plan.text.val ∨ (plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8
  max_val : mid.incarnation.send.max.val = max end1.val old.incarnation.send.max.val
  una : mid.incarnation.send.una = old.incarnation.send.una
  window : mid.incarnation.send.window = old.incarnation.send.window
  send : sent.incarnation.send = mid.incarnation.send
  una_since : mid.incarnation.retrans.una_since =
    if TcpEffect.SentArms old old plan end1 ∧
        old.incarnation.send.max = old.incarnation.send.una ∧ end1 > old.incarnation.send.max
    then now else old.incarnation.retrans.una_since
  retry : (mid.incarnation.retrans.retry_since, mid.incarnation.retrans.retransmissions,
      mid.incarnation.retrans.r1_advised) =
    if TcpEffect.SentArms old old plan end1 ∧ old.incarnation.retrans.first_handoff = .None ∧
        (old.incarnation.timers.retransmit = seq.FAR ∨ old.incarnation.ecn.timer_hold = true) ∧
        old.incarnation.send.max = old.incarnation.send.una then (now, 0#u8, false)
    else (old.incarnation.retrans.retry_since, old.incarnation.retrans.retransmissions,
      old.incarnation.retrans.r1_advised)
  probe_ms : mid.incarnation.retrans.probe_ms = old.incarnation.retrans.probe_ms
  probe_since : mid.incarnation.retrans.probe_since = old.incarnation.retrans.probe_since ∨
    TcpEffect.NoResendClock old ∧ mid.incarnation.retrans.probe_since = now
  handoff : mid.incarnation.retrans.first_handoff = .Deferred → old.incarnation.retrans.first_handoff = .Deferred
  answered : sent.incarnation.probe_answered = .Yes → old.incarnation.probe_answered = .Yes
  empty : end1 = plan.seq → mid.incarnation.retrans = old.incarnation.retrans
  timing : mid.incarnation.rtt = old.incarnation.rtt ∧ mid.incarnation.rtt_config = old.incarnation.rtt_config
  hold : mid.incarnation.ecn.timer_hold = old.incarnation.ecn.timer_hold
  deadline : mid.incarnation.timers.retransmit = old.incarnation.timers.retransmit ∨
    TcpEffect.SentArms old old plan end1 ∨ TcpEffect.SentHead old old plan end1
  timer : sent.incarnation.timers.retransmit = mid.incarnation.timers.retransmit ∨
    (mid.incarnation.send.max = mid.incarnation.send.una ∧ mid.incarnation.send.window = 0#u64 ∧
      plan.seq < mid.incarnation.send.una ∧ mid.incarnation.retrans.probe_ms = 0#u64 ∧
      mid.incarnation.ecn.timer_hold = false ∧ sent.incarnation.timers.retransmit = seq.FAR)
  tail : sent.incarnation.retrans = { mid.incarnation.retrans with
      probe_ms := sent.incarnation.retrans.probe_ms, probe_owed := sent.incarnation.retrans.probe_owed } ∨
    (mid.incarnation.send.max = mid.incarnation.send.una ∧ mid.incarnation.send.window = 0#u64 ∧
      plan.seq < mid.incarnation.send.una ∧
      sent.incarnation.retrans = (TcpEffect.sentProbeRow mid now).incarnation.retrans)

variable {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {now end1 : U64} {old mid sent : conn.Conn B E} {plan : output.Plan}

theorem sent_clocks {built : output.Built}
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    ∃ end1 mid, SentClocks old built.plan now end1 mid sent := by
  apply sent_walk_prefix iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 self6 self7 idle tc1 tc2 end1 next1 max1
    shape1 shape2 shape3 shape4 shape5 _ _ _ _ _ _ _ _ _ _ _ endVal endNe _ maxVal _ _
    retransRun controlRun tailRun _
  have retrans5 : self5.incarnation.retrans = old.incarnation.retrans := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have timer5 : self5.incarnation.timers.retransmit = old.incarnation.timers.retransmit := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have una5 : self5.incarnation.send.una = old.incarnation.send.una := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have window5 : self5.incarnation.send.window = old.incarnation.send.window := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have hold5 : self5.incarnation.ecn.timer_hold = old.incarnation.ecn.timer_hold := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have max5 : self5.incarnation.send.max = max1 := by rw [shape5]
  have answered5 : self5.incarnation.probe_answered = old.incarnation.probe_answered := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have send7 : self7.incarnation.send = self5.incarnation.send :=
    (congrArg (·.incarnation.send) (sent_control_frame controlRun)).trans
      (congrArg (·.incarnation.send) (sent_retrans_frame retransRun))
  have control := sent_control_retrans controlRun
  have arms : TcpEffect.SentArms old self5 built.plan end1 ↔
      TcpEffect.SentArms old old built.plan end1 := by
    unfold TcpEffect.SentArms
    rw [timer5, una5]
  refine ⟨end1, self7, endVal, endNe, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    sent_tail_retransmit tailRun, sent_tail_clocks tailRun⟩
  · rw [send7, max5]; exact maxVal
  · rw [send7]; exact una5
  · rw [send7]; exact window5
  · exact congrArg (·.incarnation.send) (sent_tail_frame tailRun)
  · have wrote := sent_retrans_una_since retransRun
    rw [retrans5, una5] at wrote
    rw [propext arms] at wrote
    rw [control]; exact wrote
  · have wrote := sent_retrans_retry retransRun
    rw [retrans5, una5, timer5, hold5] at wrote
    rw [propext arms] at wrote
    rw [control]; exact wrote
  · exact (TcpEffect.sentSynFinCold_probe_ms controlRun).trans
      ((TcpEffect.sentRetrans_probe_ms retransRun).trans (congrArg (·.probe_ms) retrans5))
  · have clock : TcpEffect.NoResendClock self6 → TcpEffect.NoResendClock self5 := by
      rintro (off | probed)
      · exact (sent_retrans_since retransRun).elim (fun kept => .inl (kept.symm.trans off)) (·.2.1)
      · exact .inr ((TcpEffect.sentRetrans_probe_ms retransRun).symm.trans_ne probed)
    unfold TcpEffect.NoResendClock at clock ⊢
    rw [retrans5] at clock
    have text := sent_retrans_since retransRun
    unfold TcpEffect.NoResendClock at text
    rw [retrans5] at text
    rcases sent_control_since controlRun with kept | ⟨_, off, started⟩
    · rw [kept]; exact text.imp_right And.right
    · exact .inr ⟨clock off, started⟩
  · intro put
    rw [(sent_control_kept controlRun).2.2.2.1] at put
    rcases sent_retrans_handoff retransRun with kept | ⟨_, gone⟩
    · exact (congrArg (·.first_handoff) retrans5).symm.trans (kept.symm.trans put)
    · exact nomatch gone.symm.trans put
  · rw [sent_tail_frame tailRun]
    intro yes
    have control7 := (sent_control_kept controlRun).2.2.1.resolve_right fun no => nomatch no.2.symm.trans yes
    have text6 := (sent_retrans_cold_fields retransRun).2.2.1.resolve_right
      fun no => nomatch no.2.symm.trans (control7.symm.trans yes)
    exact answered5.symm.trans (text6.symm.trans (control7.symm.trans yes))
  · intro quiet
    have none_ := not_or.mp fun takes => endNe.mpr takes quiet
    have cold : self7.incarnation.retrans = self6.incarnation.retrans := by
      cases controlRun with
      | skip _ => rfl
      | cold takes _ _ _ => exact absurd takes none_.2
    rw [cold, ← retrans5]
    rcases sent_mid retransRun with ⟨_, rfl⟩ | ⟨_, mid, _, _, kept, rfl⟩
    · rfl
    · obtain rfl := kept.no_text none_.1
      exact (TcpEffect.sentArmFields_empty _ _ _ _ _ _ _ _ quiet).2
  · rw [sent_control_frame controlRun, sent_retrans_frame retransRun, shape5, shape4, shape3, shape2, shape1]
    exact ⟨rfl, rfl⟩
  · exact (sent_control_kept controlRun).2.2.2.2.trans ((sent_retrans_hold retransRun).trans hold5)
  · have head : TcpEffect.SentHead old self5 built.plan end1 ↔ TcpEffect.SentHead old old built.plan end1 := by
      unfold TcpEffect.SentHead
      rw [una5]
    rw [sent_control_frame controlRun, ← timer5, ← arms, ← head]
    rcases sent_mid retransRun with ⟨_, rfl⟩ | ⟨rto, mid, changedMid, _, kept, rfl⟩
    · exact .inl rfl
    · by_cases moves : TcpEffect.SentArms old self5 built.plan end1 ∨ TcpEffect.SentHead old self5 built.plan end1
      · exact .inr moves
      · have written := TcpEffect.sentArmFields_retransAt old self5 mid built.plan end1 now rto changedMid
        rw [ite_eq_right (moves ∘ .inl), ite_eq_right fun on => moves (.inr on.1)] at written
        exact .inl (written.trans (by rw [kept.frame]))

/-- The last step keeps the retry clock and the wire clock. -/
theorem SentClocks.starts_kept (clocks : SentClocks old plan now end1 mid sent) :
    sent.incarnation.retrans.retry_since = mid.incarnation.retrans.retry_since ∧
      sent.incarnation.retrans.una_since = mid.incarnation.retrans.una_since := by
  rcases clocks.tail with same | ⟨_, _, _, same⟩ <;> rw [same] <;> exact ⟨rfl, rfl⟩

/-- A probe that leaves a segment put off was not the first of the closed window. -/
theorem SentClocks.probed_again (put : sent.incarnation.retrans.first_handoff = .Deferred)
    (probed : sent.incarnation.retrans = (TcpEffect.sentProbeRow mid now).incarnation.retrans) :
    mid.incarnation.retrans.probe_ms ≠ 0#u64 := fun first =>
  nomatch ((congrArg (·.first_handoff) probed).trans (ite_eq_left first)).symm.trans put

/-- After a probe no segment waits, when nothing was put off between two probes. -/
theorem SentClocks.probe_rests (clocks : SentClocks old plan now end1 mid sent)
    (apart : old.incarnation.retrans.probe_ms ≠ 0#u64 → old.incarnation.retrans.first_handoff = .None)
    (atUna : mid.incarnation.send.max = mid.incarnation.send.una)
    (probed : sent.incarnation.retrans = (TcpEffect.sentProbeRow mid now).incarnation.retrans) :
    ¬ SegmentWaits sent := by
  rintro (flight | put)
  · change sent.incarnation.send.una.val < sent.incarnation.send.max.val at flight
    rw [clocks.send, atUna] at flight
    exact Nat.lt_irrefl _ flight
  · have again := SentClocks.probed_again put probed
    have waited := ((congrArg (·.first_handoff) probed).trans (ite_eq_right again)).symm.trans put
    exact nomatch (apart (clocks.probe_ms.symm.trans_ne again)).symm.trans (clocks.handoff waited)

/-- The last step keeps the count and the R1 mark, or the first probe of a closed window starts them
again and no segment waits. -/
theorem SentClocks.count_kept (clocks : SentClocks old plan now end1 mid sent)
    (apart : old.incarnation.retrans.probe_ms ≠ 0#u64 → old.incarnation.retrans.first_handoff = .None) :
    (sent.incarnation.retrans.retransmissions = mid.incarnation.retrans.retransmissions ∧
      sent.incarnation.retrans.r1_advised = mid.incarnation.retrans.r1_advised) ∨
    (¬ SegmentWaits sent ∧ sent.incarnation.retrans.retransmissions = 0#u8 ∧
      sent.incarnation.retrans.r1_advised = false) := by
  rcases clocks.tail with same | ⟨atUna, _, _, probed⟩
  · rw [same]; exact .inl ⟨rfl, rfl⟩
  · by_cases first : mid.incarnation.retrans.probe_since = seq.FAR
    · exact .inr ⟨clocks.probe_rests apart atUna probed,
        (congrArg (·.retransmissions) probed).trans (ite_eq_left first),
        (congrArg (·.r1_advised) probed).trans (ite_eq_left first)⟩
    · exact .inl ⟨(congrArg (·.retransmissions) probed).trans (ite_eq_right first),
        (congrArg (·.r1_advised) probed).trans (ite_eq_right first)⟩

end TcpLayerTopEmitSentClocks
