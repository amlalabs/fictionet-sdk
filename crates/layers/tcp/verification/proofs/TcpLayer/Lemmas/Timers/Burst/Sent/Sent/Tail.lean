import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Output.Sent
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Fields
import TcpLayer.Lemmas.Timers.Emit.Sent.SentColdRetryFields

/-! # The last two steps of `sent`: the cold state of a control segment, and the tail

The tail takes the persist step (`TcpEffect.sentPersist`); then it arms the idle
timer and may clear `owes`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopTimersBurstSent

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row sent : conn.Conn B E} {plan : output.Plan} {now : U64}

/-- The fields the cold state of a control segment writes; every other field is the row's. -/
theorem sent_control_frame {prevMax endSeq : U64}
    (run : TcpEffect.SentSynFinColdRun iR iM eR eM row plan prevMax endSeq now sent) :
    sent = { row with
      incarnation.cold_mask := sent.incarnation.cold_mask
      incarnation.probe_answered := sent.incarnation.probe_answered
      incarnation.retrans := sent.incarnation.retrans
      incarnation.ecn := sent.incarnation.ecn
      incarnation.send_cold := sent.incarnation.send_cold } := by
  cases run with
  | skip _ => rfl
  | cold _ _ _ ran => exact (sent_cold_fields iR iM eR eM _ _ _ _ _ _ ran).1

/-- What the cold state of a control segment keeps in the fields it writes. -/
theorem sent_control_kept {prevMax endSeq : U64}
    (run : TcpEffect.SentSynFinColdRun iR iM eR eM row plan prevMax endSeq now sent) :
    sent.incarnation.send_cold.rxt = row.incarnation.send_cold.rxt ∧
    (sent.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    (sent.incarnation.probe_answered = row.incarnation.probe_answered ∨
      (row.incarnation.probe_answered = conn.Answered.Yes ∧
        sent.incarnation.probe_answered = conn.Answered.No)) ∧
    sent.incarnation.retrans.first_handoff = row.incarnation.retrans.first_handoff ∧
    sent.incarnation.ecn.timer_hold = row.incarnation.ecn.timer_hold := by
  cases run with
  | skip _ => exact ⟨rfl, rfl, .inl rfl, rfl, rfl⟩
  | cold _ _ _ ran => exact (sent_cold_fields iR iM eR eM _ _ _ _ _ _ ran).2

/-- The cold state of a control segment writes only the probe clock and the probe mark of the
retry limits. -/
theorem sent_control_retrans {prevMax endSeq : U64}
    (run : TcpEffect.SentSynFinColdRun iR iM eR eM row plan prevMax endSeq now sent) :
    sent.incarnation.retrans = { row.incarnation.retrans with
      probe_since := sent.incarnation.retrans.probe_since
      probe_seen := sent.incarnation.retrans.probe_seen } := by
  cases run with
  | skip _ => rfl
  | cold _ _ _ ran => exact sent_cold_retrans ran

/-- The cold state of a control segment starts the probe clock only for sequence space, where no clock of a
segment sent again runs. -/
theorem sent_control_since {prevMax endSeq : U64}
    (run : TcpEffect.SentSynFinColdRun iR iM eR eM row plan prevMax endSeq now sent) :
    sent.incarnation.retrans.probe_since = row.incarnation.retrans.probe_since ∨
      plan.seq.val < endSeq.val ∧ TcpEffect.NoResendClock row ∧ sent.incarnation.retrans.probe_since = now := by
  cases run with
  | skip _ => exact .inl rfl
  | cold _ _ _ ran => exact (TcpLayerTopTimersEmitSent.sent_cold_probe iR iM eR eM _ _ _ _ _ _ ran).1

/-- The row the tail of `sent` answers, over `armed`, the row its persist step leaves. -/
structure SentTailKept (armed sent : conn.Conn B E) (idle : Bool) : Prop where
  frame : sent = { armed with
    owes := sent.owes
    incarnation.timers.idle := sent.incarnation.timers.idle
    incarnation.timers.wake := sent.incarnation.timers.wake
    incarnation.keep_alive_at := sent.incarnation.keep_alive_at
    incarnation.user_timeout_at := sent.incarnation.user_timeout_at }
  idle_off : idle = false → sent.incarnation.timers.idle = armed.incarnation.timers.idle ∧
    sent.incarnation.keep_alive_at = armed.incarnation.keep_alive_at ∧
    sent.incarnation.user_timeout_at = armed.incarnation.user_timeout_at
  idle_on : idle = true →
    sent.incarnation.timers.idle = TcpEffect.idleAt armed ∧
    sent.incarnation.keep_alive_at = TcpEffect.keepAliveAt armed ∧
    sent.incarnation.user_timeout_at = TcpEffect.userTimeoutAt armed

/-- The tail of `sent` answers the row its persist step leaves. -/
theorem sent_tail_kept {idle changed : Bool}
    (run : TcpEffect.SentTailRun iR iM eR eM row plan now idle changed sent) :
    ∃ unsent, conn.Conn.unsent iR iM eR eM row = ok unsent ∧
      SentTailKept (TcpEffect.sentPersist row plan unsent now changed).1 sent idle := by
  cases run with
  | @mk unsent _ self8 self9 left arm settle _ =>
    refine ⟨unsent, left, ?_⟩
    generalize (TcpEffect.sentPersist row plan unsent now changed).1 = armed at arm ⊢
    have idled : SentTailKept armed self8 idle := by
      cases arm with
      | off off => exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun on => absurd (off.symm.trans on) (by decide)⟩
      | on on ran =>
        obtain rfl := Library.ok_inj ((TcpEffect.arm_idle_eq iR iM eR eM _).symm.trans ran)
        exact ⟨rfl, fun off => absurd (off.symm.trans on) (by decide), fun _ => ⟨rfl, rfl, rfl⟩⟩
    have settled : SentTailKept armed self9 idle := by
      cases settle with
      | unchanged _ => exact idled
      | settle _ ran =>
        rw [TcpEffect.settle_eq] at ran
        obtain rfl := Library.ok_inj ran
        exact ⟨by rw [idled.frame], idled.idle_off, idled.idle_on⟩
    unfold TcpEffect.sentFinalRow
    split
    · exact ⟨by rw [settled.frame], settled.idle_off, settled.idle_on⟩
    · exact settled

/-- The fields the tail of `sent` writes; every other field is the row's. -/
theorem sent_tail_frame {idle changed : Bool}
    (run : TcpEffect.SentTailRun iR iM eR eM row plan now idle changed sent) :
    sent = { row with
      owes := sent.owes
      incarnation.timers.retransmit := sent.incarnation.timers.retransmit
      incarnation.timers.persist := sent.incarnation.timers.persist
      incarnation.timers.idle := sent.incarnation.timers.idle
      incarnation.timers.wake := sent.incarnation.timers.wake
      incarnation.keep_alive_at := sent.incarnation.keep_alive_at
      incarnation.user_timeout_at := sent.incarnation.user_timeout_at
      incarnation.retrans.probe_since := sent.incarnation.retrans.probe_since
      incarnation.retrans.retransmissions := sent.incarnation.retrans.retransmissions
      incarnation.retrans.r1_advised := sent.incarnation.retrans.r1_advised
      incarnation.retrans.first_handoff := sent.incarnation.retrans.first_handoff
      incarnation.retrans.probe_ms := sent.incarnation.retrans.probe_ms
      incarnation.retrans.probe_owed := sent.incarnation.retrans.probe_owed } := by
  obtain ⟨unsent, _, kept⟩ := sent_tail_kept run
  rcases TcpEffect.sentPersist_cases row plan unsent now changed with ⟨same, _⟩ | ⟨same, _⟩ | ⟨_, same, _⟩ <;>
    rw [kept.frame, same]
  · rfl
  · have timers : TcpEffect.sentProbeTimers row = { row.incarnation.timers with
        retransmit := (TcpEffect.sentProbeTimers row).retransmit } := by
      unfold TcpEffect.sentProbeTimers
      split <;> rfl
    unfold TcpEffect.sentProbeRow
    rw [timers]

/-- The tail of `sent` writes at most the wait and the debt of the retry limits, except after a probe of a
closed window, which writes what `Conn::sent_probe` writes. -/
theorem sent_tail_clocks {idle changed : Bool}
    (run : TcpEffect.SentTailRun iR iM eR eM row plan now idle changed sent) :
    sent.incarnation.retrans = { row.incarnation.retrans with
      probe_ms := sent.incarnation.retrans.probe_ms, probe_owed := sent.incarnation.retrans.probe_owed } ∨
    (row.incarnation.send.max = row.incarnation.send.una ∧ row.incarnation.send.window = 0#u64 ∧
      plan.seq < row.incarnation.send.una ∧
      sent.incarnation.retrans = (TcpEffect.sentProbeRow row now).incarnation.retrans) := by
  obtain ⟨unsent, _, kept⟩ := sent_tail_kept run
  rw [kept.frame]
  rcases TcpEffect.sentPersist_cases row plan unsent now changed with ⟨same, _⟩ | ⟨same, _, probed⟩ | ⟨_, same, _⟩ <;>
    rw [same]
  · exact .inl rfl
  · exact .inr ⟨probed.1, probed.2.1, probed.2.2, rfl⟩
  · exact .inl rfl

/-- The tail of `sent` keeps the retransmission deadline, except on the first probe of a closed
window (in `Conn::sent_probe` `first && !timer_hold`), which stops the timer. -/
theorem sent_tail_retransmit {idle changed : Bool}
    (run : TcpEffect.SentTailRun iR iM eR eM row plan now idle changed sent) :
    sent.incarnation.timers.retransmit = row.incarnation.timers.retransmit ∨
    (row.incarnation.send.max = row.incarnation.send.una ∧ row.incarnation.send.window = 0#u64 ∧
      plan.seq < row.incarnation.send.una ∧ row.incarnation.retrans.probe_ms = 0#u64 ∧
      row.incarnation.ecn.timer_hold = false ∧ sent.incarnation.timers.retransmit = seq.FAR) := by
  obtain ⟨unsent, _, kept⟩ := sent_tail_kept run
  rw [kept.frame]
  rcases TcpEffect.sentPersist_cases row plan unsent now changed with ⟨same, _⟩ | ⟨same, _, probed⟩ | ⟨_, same, _⟩ <;>
    rw [same]
  · exact .inl rfl
  · change (TcpEffect.sentProbeTimers row).retransmit = _ ∨ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      (TcpEffect.sentProbeTimers row).retransmit = _
    unfold TcpEffect.sentProbeTimers
    split
    · rename_i first
      exact .inr ⟨probed.1, probed.2.1, probed.2.2, first.1, by simpa using first.2, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

end TcpLayerTopTimersBurstSent
