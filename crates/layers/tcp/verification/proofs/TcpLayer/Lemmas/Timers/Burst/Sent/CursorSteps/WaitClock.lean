import TcpLayer.Effect.Output.Sent.Persist
import TcpLayer.Effect.Output.SentZwp
import TcpLayer.Lemmas.Timers.Burst.Sent.IdleDeadlineLater

/-! # The clock of what waits for delivery, through a send

`sent_wait_clock` compares the row before a send with the row its persist step leaves (`sentPersist`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersBurstSent

variable {B E : Type}

/-- The clocks of a row before a send. -/
structure QuietClocks (row : conn.Conn B E) : Prop where
  /-- With no flight, an armed, unheld retransmission timer belongs to the first deferred handover. -/
  handoff : row.incarnation.send.una = row.incarnation.send.max → row.incarnation.timers.retransmit ≠ seq.FAR →
    row.incarnation.ecn.timer_hold = false → row.incarnation.retrans.first_handoff = .Deferred
  /-- A closed window with nothing waiting for delivery has no clock. -/
  clock : row.incarnation.state ≠ .TimeWait → row.incarnation.send.window = 0#u64 → row.incarnation.send.iss.val < row.incarnation.send.una.val →
    ¬ TcpEffect.undelivered row = true → row.incarnation.retrans.probe_since = seq.FAR
  /-- Between the probes of a closed window the row still probes it. -/
  probes : row.incarnation.state ≠ .TimeWait → row.incarnation.retrans.probe_ms ≠ 0#u64 → TcpEffect.probing row = true

/-- The retry clock starts when the segment takes sequence space with nothing in flight and no timer of its own. -/
def StartsRetry (before : conn.Conn B E) (plan : output.Plan) (endSeq : U64) : Prop :=
  (endSeq ≠ plan.seq ∧ (before.incarnation.timers.retransmit = seq.FAR ∨ before.incarnation.send.max = before.incarnation.send.una)) ∧
    before.incarnation.retrans.first_handoff = .None ∧
    (before.incarnation.timers.retransmit = seq.FAR ∨ before.incarnation.ecn.timer_hold = true) ∧ before.incarnation.send.max = before.incarnation.send.una

/-- What the steps of a send before its tail write of the fields that say what waits, since when, and when the next
probe goes. -/
structure SentStepClocks (now : U64) (before row : conn.Conn B E) (plan : output.Plan) (endSeq : U64) : Prop where
  una : row.incarnation.send.una = before.incarnation.send.una
  iss : row.incarnation.send.iss = before.incarnation.send.iss
  window : row.incarnation.send.window = before.incarnation.send.window
  highest : row.incarnation.send.max.val = max endSeq.val before.incarnation.send.max.val
  wait : row.incarnation.retrans.probe_ms = before.incarnation.retrans.probe_ms
  since : row.incarnation.retrans.probe_since = before.incarnation.retrans.probe_since ∨
    plan.seq.val < endSeq.val ∧ TcpEffect.NoResendClock before ∧ row.incarnation.retrans.probe_since = now
  handoff : row.incarnation.retrans.first_handoff = before.incarnation.retrans.first_handoff ∨
    before.incarnation.send.max.val < endSeq.val ∧ row.incarnation.retrans.first_handoff = .None
  started : StartsRetry before plan endSeq →
    row.incarnation.retrans.retry_since = now ∧ row.incarnation.retrans.retransmissions = 0#u8
  kept : ¬ StartsRetry before plan endSeq → row.incarnation.retrans.retry_since = before.incarnation.retrans.retry_since
  owed : row.incarnation.retrans.probe_owed = before.incarnation.retrans.probe_owed
  persist : row.incarnation.timers.persist = before.incarnation.timers.persist
  rtt : row.incarnation.rtt = before.incarnation.rtt
  /-- A segment that takes no sequence space leaves the time of the first probe and what waits for the window. -/
  first : endSeq = plan.seq → row.incarnation.retrans.una_since = before.incarnation.retrans.una_since
  probing : endSeq = plan.seq → TcpEffect.probing row = TcpEffect.probing before

/-- A segment waits for its acknowledgment, or the layer below put it off. -/
private abbrev Flies (row : conn.Conn B E) : Prop :=
  row.incarnation.send.una.val < row.incarnation.send.max.val ∨ row.incarnation.retrans.first_handoff = .Deferred

private theorem undelivered_iff_flies {row : conn.Conn B E} :
    TcpEffect.undelivered row = true ↔ Flies row ∨ row.incarnation.retrans.probe_ms ≠ 0#u64 :=
  TcpEffect.undelivered_iff.trans or_assoc.symm

variable {before row : conn.Conn B E} {plan : output.Plan} {endSeq now : U64}

theorem sent_wait_clock {changed : Bool}
    (quiet : QuietClocks before) (steps : SentStepClocks now before row plan endSeq)
    (answered : row.incarnation.probe_answered = before.incarnation.probe_answered)
    (ordered : before.incarnation.send.una.val ≤ before.incarnation.send.max.val)
    (seqLe : plan.seq.val ≤ before.incarnation.send.max.val)
    (endGe : plan.seq.val ≤ endSeq.val)
    (starts : endSeq ≠ plan.seq → before.incarnation.send.una.val ≤ plan.seq.val)
    (acked : plan.seq.val < before.incarnation.send.una.val →
      before.incarnation.send.iss.val < before.incarnation.send.una.val)
    (positive : TcpEffect.sentProbeMs row ≠ 0#u64) :
    SentWaitClock now before (TcpEffect.sentPersist row plan (TcpEffect.unsentOf row) now changed).1 := by
  have flies : Flies before → Flies row := by
    have max := steps.highest
    have una := congrArg UScalar.val steps.una
    have handoff := steps.handoff
    unfold Flies
    rintro (flight | put)
    · left; omega
    · exact handoff.symm.imp (fun past => by omega) (·.trans put)
  have fresh : ¬ Flies before → Flies row →
      row.incarnation.retrans.retry_since = now ∧ row.incarnation.retrans.retransmissions = 0#u8 := by
    intro none some
    obtain ⟨landed, unmarked⟩ := not_or.mp none
    have marker : before.incarnation.retrans.first_handoff = .None := by
      cases mark : before.incarnation.retrans.first_handoff
      · rfl
      · exact absurd mark unmarked
    have flat : before.incarnation.send.max = before.incarnation.send.una := UScalar.eq_of_val_eq (by omega)
    have flight : before.incarnation.send.max.val < endSeq.val := by
      have max := steps.highest
      have una := congrArg UScalar.val steps.una
      rcases some with flight | put
      · omega
      · rcases steps.handoff with same | past
        · exact absurd (same.symm.trans put) unmarked
        · exact past.1
    refine steps.started ⟨⟨fun same => ?_, .inr flat⟩, marker, ?_, flat⟩
    · rw [same] at flight; omega
    · by_contra armed
      obtain ⟨set_, unheld⟩ := not_or.mp armed
      exact unmarked (quiet.handoff flat.symm set_ (by simpa using unheld))
  have asks : before.incarnation.state ≠ .TimeWait → before.incarnation.retrans.probe_ms ≠ 0#u64 →
      ¬ Flies row → TcpEffect.probing row = true := by
    intro up probed none
    have max := steps.highest
    have una := congrArg UScalar.val steps.una
    refine (steps.probing ?_).trans (quiet.probes up probed)
    by_contra used
    have := starts used
    have : endSeq.val ≠ plan.seq.val := fun same => used (UScalar.eq_of_val_eq same)
    exact none (.inl (by omega))
  have sinceOf : before.incarnation.state ≠ .TimeWait → TcpEffect.undelivered row = true →
      TcpEffect.undeliveredSince row = now ∨ TcpEffect.undeliveredSince row = seq.FAR ∨
        TcpEffect.undelivered before = true ∧
          TcpEffect.undeliveredSince row = TcpEffect.undeliveredSince before := by
    intro up waits
    have retry : row.incarnation.retrans.retry_since = now ∨
        row.incarnation.retrans.retry_since = before.incarnation.retrans.retry_since :=
      (em (StartsRetry before plan endSeq)).imp (steps.started · |>.1) steps.kept
    unfold TcpEffect.undeliveredSince
    rw [steps.window, steps.iss, steps.una]
    by_cases waited : TcpEffect.undelivered before = true
    · split
      · exact steps.since.symm.imp (·.2.2) fun same => .inr ⟨waited, same⟩
      · exact retry.imp_right fun same => .inr ⟨waited, same⟩
    · obtain ⟨none, unprobed⟩ := not_or.mp (fun h => waited (undelivered_iff_flies.mpr h))
      split
      · rename_i shut
        rcases steps.since with same | started
        · exact .inr (.inl (same.trans (quiet.clock up shut.1 shut.2 waited)))
        · exact .inl started.2.2
      · refine .inl (fresh none ?_).1
        exact (undelivered_iff_flies.mp waits).resolve_right fun probed => unprobed (steps.wait ▸ probed)
  have startsOf : TcpEffect.undelivered row = true → ¬ TcpEffect.undelivered before = true →
      row.incarnation.retrans.retransmissions = 0#u8 := by
    intro waits new
    obtain ⟨none, unprobed⟩ := not_or.mp (fun h => new (undelivered_iff_flies.mpr h))
    exact (fresh none ((undelivered_iff_flies.mp waits).resolve_right fun probed =>
      unprobed (steps.wait ▸ probed))).2
  have answersOn : TcpEffect.resendAnswered before = true → TcpEffect.resendAnswered row = true := fun yes => by
    obtain ⟨told, waits⟩ := TcpEffect.resendAnswered_iff.mp yes
    refine TcpEffect.resendAnswered_iff.mpr ⟨answered.trans told, fun flat => waits (UScalar.eq_of_val_eq ?_)⟩
    have := congrArg UScalar.val flat
    rw [steps.highest, steps.una] at this
    omega
  rcases TcpEffect.sentPersist_cases row plan (TcpEffect.unsentOf row) now changed with
    ⟨ended, over⟩ | ⟨went, waits, flat, shut, below⟩ | ⟨time, plain, _, _⟩
  · have left_ : TcpEffect.undelivered (TcpEffect.probesEnded (TcpEffect.withPersist row seq.FAR)) = true →
        TcpEffect.undelivered row = true := fun waits =>
      undelivered_iff_flies.mpr (.inl ((undelivered_iff_flies.mp waits).resolve_right fun probed => probed rfl))
    rw [ended]
    refine ⟨fun up waits => undelivered_iff_flies.mpr (.inl ?_), fun _ waits => startsOf (left_ waits),
      fun up waits => sinceOf up (left_ waits), answersOn⟩
    rcases undelivered_iff_flies.mp waits with was | probed
    · exact flies was
    · by_contra none
      have on := TcpEffect.probing_iff.mp (asks up probed none)
      exact over.elim (fun off => Bool.noConfusion (on.2.2.2.symm.trans off)) fun flight => flight on.2.1
  · rw [went]
    have shutBefore : before.incarnation.send.window = 0#u64 := steps.window.symm.trans shut
    have past := acked (steps.una ▸ below)
    have waiting : TcpEffect.undelivered (TcpEffect.sentProbeRow row now) = true :=
      undelivered_iff_flies.mpr (.inr positive)
    have clock : TcpEffect.undeliveredSince (TcpEffect.sentProbeRow row now) =
        if row.incarnation.retrans.probe_since = seq.FAR then now
        else row.incarnation.retrans.probe_since :=
      ite_eq_left ⟨shut, by change row.incarnation.send.iss.val < row.incarnation.send.una.val
                            rw [steps.iss, steps.una]; exact past⟩
    have count : (TcpEffect.sentProbeRow row now).incarnation.retrans.retransmissions =
      if row.incarnation.retrans.probe_since = seq.FAR then 0#u8 else row.incarnation.retrans.retransmissions := rfl
    refine ⟨fun _ _ => waiting, fun up _ new => ?_, fun up _ => ?_, fun yes =>
      absurd flat (TcpEffect.resendAnswered_iff.mp (answersOn yes)).2⟩
    · rw [count]
      split
      · rfl
      · rename_i later
        rcases steps.since with same | started
        · exact absurd (same.trans (quiet.clock up shutBefore past new)) later
        · have := starts fun same => started.1.ne (congrArg UScalar.val same).symm
          have none_ := congrArg UScalar.val flat
          rw [steps.highest, steps.una] at none_
          rw [steps.una] at below
          omega
    · rw [clock]
      split
      · exact .inl rfl
      · rename_i later
        refine steps.since.symm.imp (·.2.2) fun same => .inr ⟨?_, same.trans ?_⟩
        · by_contra none
          exact later (same.trans (quiet.clock up shutBefore past none))
        exact (ite_eq_left ⟨shutBefore, past⟩).symm
  · rw [plain]
    exact ⟨fun up waits => undelivered_iff_flies.mpr ((undelivered_iff_flies.mp waits).imp flies (steps.wait ▸ ·)),
      fun _ => startsOf, sinceOf, answersOn⟩

end TcpLayerTopTimersBurstSent
