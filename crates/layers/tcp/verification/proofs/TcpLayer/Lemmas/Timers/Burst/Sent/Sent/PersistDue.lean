import RttProofs
import TcpLayer.Effect.Output.Constants
import TcpLayer.Lemmas.Timers.Burst.ProbeWork
import TcpLayer.Lemmas.Timers.Burst.Sent.Bits
import TcpLayer.Lemmas.Timers.Burst.Sent.CursorSteps.WaitClock

/-! # A send makes no probe due

The persist step at the end of `sent` ends the probes, records the probe that went and sets its timer a positive wait
after `now`, or lets the persist timer run. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst

set_option autoImplicit false

namespace TcpLayerTopTimersBurstSent

variable {B E : Type} {before row : conn.Conn B E} {plan : output.Plan} {endSeq now : U64}

/-- The wait after a probe is positive when the RTO is at least a second and at most the
estimator's maximum. -/
theorem sentProbeMs_pos {row : conn.Conn B E} (rto : 1000 ≤ row.incarnation.rtt.rto.val)
    (cap : ∀ cap, (RttProofs.config row.incarnation.rtt_config).maximum = some cap →
      row.incarnation.rtt.rto.val ≤ cap) : 0 < (TcpEffect.sentProbeMs row).val := by
  have far : 1000 ≤ seq.FAR.val := by rw [seq.FAR_val]; decide
  unfold TcpEffect.sentProbeMs
  split
  · rw [TcpEffect.rtoMs_val]
    omega
  · rename_i running
    have positive : 0 < row.incarnation.retrans.probe_ms.val :=
      Nat.pos_of_ne_zero fun zero => running (UScalar.eq_of_val_eq zero)
    have doubled : 0 < (core.num.U64.saturating_add row.incarnation.retrans.probe_ms
        row.incarnation.retrans.probe_ms).val := by
      rw [Library.u64_saturating_add_val]
      have := U64.max_eq
      omega
    cases ceiling : row.incarnation.rtt_config.maximum with
    | none => exact doubled
    | some top =>
      have bound := cap top.val (by simp [RttProofs.config, ceiling])
      dsimp only
      rw [TcpEffect.lesser_val]
      omega

/-- The row after the persist step of a send, by what its probes do. -/
inductive ProbesAfter (now : U64) (row : conn.Conn B E) (plan : output.Plan) : conn.Conn B E → Prop
  /-- Nothing waits for the window any more, or a segment is in flight. -/
  | ended (quiet : TcpEffect.probing row = false) :
      ProbesAfter now row plan (TcpEffect.probesEnded (TcpEffect.withPersist row seq.FAR))
  /-- The segment was the probe; the next one is not due yet. -/
  | went (probing : TcpEffect.probing row = true)
      (probed : (TcpEffect.sentProbeRow row now).incarnation.retrans.probe_ms ≠ 0#u64)
      (later : timerReached (TcpEffect.sentProbeRow row now).incarnation.timers.persist now = 0) :
      ProbesAfter now row plan (TcpEffect.sentProbeRow row now)
  | timed (time : U64) (later : timerReached time now ≤ timerReached row.incarnation.timers.persist now)
      (other : TcpEffect.probing row = true → ¬ plan.seq < row.incarnation.send.una) :
      ProbesAfter now row plan (TcpEffect.withPersist (TcpEffect.probeNext row) time)

theorem probesAfter (rto : 1000 ≤ row.incarnation.rtt.rto.val)
    (cap : ∀ cap, (RttProofs.config row.incarnation.rtt_config).maximum = some cap →
      row.incarnation.rtt.rto.val ≤ cap)
    (acked : plan.seq < row.incarnation.send.una → row.incarnation.send.iss.val < row.incarnation.send.una.val)
    (changed : Bool) :
    ProbesAfter now row plan (TcpEffect.sentPersist row plan (TcpEffect.unsentOf row) now changed).1 := by
  rcases TcpEffect.sentPersist_cases row plan (TcpEffect.unsentOf row) now changed with
    ⟨same, over⟩ | ⟨same, waits, flat, shut, below⟩ | ⟨time, same, when, other⟩ <;> rw [same]
  · refine .ended (Bool.eq_false_iff.mpr fun probes => ?_)
    obtain ⟨_, flat, _, waits⟩ := TcpEffect.probing_iff.mp probes
    exact over.elim (fun none => Bool.noConfusion (waits.symm.trans none)) (· flat)
  · have positive := sentProbeMs_pos rto cap
    exact .went (TcpEffect.probing_iff.mpr ⟨shut, flat, acked below, waits⟩)
      (fun zero => positive.ne' (congrArg UScalar.val zero)) (timerReached_sat_add_pos now _ positive)
  · refine .timed time ?_ fun probes below => ?_
    · rcases when with rfl | rfl
      · exact le_rfl
      · refine (timerReached_sat_add_pos now _ ?_).trans_le (Nat.zero_le _)
        have retry := TcpEffect.rtoMs_val row
        have far : 1000 ≤ seq.FAR.val := by rw [seq.FAR_val]; decide
        unfold TcpEffect.persistMsOf
        split
        · rw [output.SWS_OVERRIDE_MS_val]; decide
        · omega
    · obtain ⟨shut, flat, _, waits⟩ := TcpEffect.probing_iff.mp probes
      exact other ⟨waits, flat, shut, below⟩

/-- With a probe just gone only the delayed ACK is left. -/
private theorem sentProbe_work (probed : (TcpEffect.sentProbeRow row now).incarnation.retrans.probe_ms ≠ 0#u64)
    (later : timerReached (TcpEffect.sentProbeRow row now).incarnation.timers.persist now = 0) :
    probeWork now (TcpEffect.sentProbeRow row now) ≤ ackRuns row := by
  unfold probeWork
  rw [ite_eq_right probed, later, Nat.zero_add]
  split
  · refine ackRuns_le (.inr ?_)
    change (TcpEffect.sentProbeTimers row).ack = _
    unfold TcpEffect.sentProbeTimers
    split <;> rfl
  · exact Nat.zero_le _

/-- After the probe has gone none is owed or due. -/
theorem ProbesAfter.clear {after : conn.Conn B E} (probes : ProbesAfter now row plan after)
    (probing : TcpEffect.probing row = true) (below : plan.seq < row.incarnation.send.una) :
    after.incarnation.retrans.probe_owed = .No ∧ probeWork now after ≤ ackRuns row := by
  cases probes with
  | ended quiet =>
    refine ⟨rfl, (probeWork_of_not_probing ?_).trans_le (Nat.zero_le _)⟩
    exact quiet
  | went _ probed later => exact ⟨rfl, sentProbe_work probed later⟩
  | timed _ _ other => exact absurd below (other probing)

/-- A send leaves no more probe work. -/
theorem ProbesAfter.work_le {after : conn.Conn B E} (probes : ProbesAfter now row plan after)
    (steps : SentStepClocks now before row plan endSeq)
    (endGe : plan.seq.val ≤ endSeq.val)
    (starts : endSeq ≠ plan.seq → before.incarnation.send.una.val ≤ plan.seq.val)
    (state : HasFourTuple after.incarnation.state → HasFourTuple before.incarnation.state)
    (ack : row.incarnation.timers.ack = seq.FAR ∨ row.incarnation.timers.ack = before.incarnation.timers.ack) :
    probeWork now after ≤ probeWork now before := by
  have sent (used : endSeq ≠ plan.seq) : TcpEffect.probing row = false := TcpEffect.probing_of_max_ne fun flat => by
    have := starts used
    have := steps.highest
    have := congrArg UScalar.val steps.una
    have : row.incarnation.send.max.val = row.incarnation.send.una.val := congrArg UScalar.val flat
    exact used (UScalar.eq_of_val_eq (by omega))
  cases probes with
  | ended quiet => exact le_of_eq_of_le (probeWork_of_not_probing quiet) (Nat.zero_le _)
  | went on probed later =>
    have empty : endSeq = plan.seq := not_not.mp fun used => Bool.false_ne_true ((sent used).symm.trans on)
    by_cases four : HasFourTuple (TcpEffect.sentProbeRow row now).incarnation.state
    · exact (sentProbe_work probed later).trans ((ackRuns_le ack).trans
        (ackRuns_le_probeWork (state four) ((steps.probing empty).symm.trans on)))
    · exact (probeWork_of_no_tuple four).trans_le (Nat.zero_le _)
  | timed time later _ =>
    by_cases empty : endSeq = plan.seq
    · refine probeWork_le state (fun on => (steps.probing empty).symm.trans on) steps.wait
        (TcpEffect.probeNext_no.trans (by rw [steps.owed])) ack ?_ fun _ =>
        later.trans ?_
      · refine le_of_eq (congrArg UScalar.val (Eq.symm ?_))
        change core.num.U64.saturating_add row.incarnation.retrans.una_since (TcpEffect.rtoMs row) = _
        rw [steps.first empty]
        unfold TcpEffect.rtoMs
        rw [steps.rtt]
      · rw [steps.persist]
        exact le_max_right _ _
    · exact le_of_eq_of_le (probeWork_of_not_probing (sent empty)) (Nat.zero_le _)

end TcpLayerTopTimersBurstSent
