import Http3EngineSpec.HistoryUpdates

namespace Http3Engine.Refinement

open Classical

/-- Every old completed response survives an actual same-epoch step unless
its push has acquired the real retirement tombstone. The saved object is
retained literally; it is never chosen again from a later execution. -/
theorem CompletionLedgerTrace.archive_existing_step {c : Config} {negotiated : Negotiated}
    {events : List Event} {before after : Connection} {ledger nextLedger : List SavedReception}
    (trace : CompletionLedgerTrace c (initial c negotiated) events before ledger)
    (client : c.role = .client) {event : Event} (transition : Step c before event after)
    (recorded : RecordCompletion before event ledger nextLedger) (epoch : before.epoch = after.epoch) :
    activeCompleted after ledger = (activeCompleted before ledger).filter
      (fun reception => decide (¬ DiscardedPush after reception.id)) := by
  classical
  have nextTrace := trace.append transition recorded
  have continuity := PromiseContinuity.step client
    (run_push_direction trace.execution) (run_push_bound trace.execution) transition
  unfold activeCompleted
  rw [List.filter_filterMap]
  apply filter_map_agree
  intro saved member
  by_cases current : saved.epoch = before.epoch
  · have future : saved.epoch = after.epoch := current.trans epoch
    have oldRetained := trace.active_iff client member current
    have nextRetained := nextTrace.active_iff client (recorded.keeps saved member) future
    by_cases discarded : DiscardedPush after saved.reception.id
    · have noNext : ¬ RetainedCompletion after saved.reception.id := fun h => (nextRetained.mp h) discarded
      simp only [← epoch]
      by_cases previous : RetainedCompletion before saved.reception.id <;>
        simp [current, noNext, previous, Option.filter, discarded]
    · have noOld : ¬ DiscardedPush before saved.reception.id :=
        fun h => discarded (continuity.discarded epoch saved.reception.id h)
      simp only [← epoch]
      simp [current, nextRetained.mpr discarded, oldRetained.mpr noOld, Option.filter, discarded]
  · have future : saved.epoch ≠ after.epoch := fun h => current (h.trans epoch.symm)
    simp [current, future]

theorem CompletionLedgerTrace.archive_old_epoch {c : Config} {negotiated : Negotiated}
    {events : List Event} {before after : Connection} {ledger : List SavedReception}
    (trace : CompletionLedgerTrace c (initial c negotiated) events before ledger)
    (client : c.role = .client) (epoch : before.epoch < after.epoch) :
    activeCompleted after ledger = [] := by
  classical
  apply List.filterMap_eq_nil_iff.mpr
  intro saved member
  have bounded := (trace.status client saved member).1
  have different : saved.epoch ≠ after.epoch := by omega
  simp [different]

#print axioms CompletionLedgerTrace.archive_existing_step
#print axioms CompletionLedgerTrace.archive_old_epoch

end Http3Engine.Refinement
