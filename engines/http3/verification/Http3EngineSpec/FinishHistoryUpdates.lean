import Http3EngineSpec.HistoryUpdates

namespace Http3Engine.Refinement

theorem active_completed_new_delivery (state : Connection) (ledger : List SavedReception)
    (push : Nat) (next : Push)
    (fresh : ∀ saved ∈ ledger, saved.epoch = state.epoch → saved.reception.id ≠ push) :
    activeCompleted (Http3Engine.putPush state push next) ledger = activeCompleted state ledger := by
  classical
  unfold activeCompleted
  apply filter_map_agree
  intro saved member
  by_cases current : saved.epoch = state.epoch
  · have different := fresh saved member current
    simp [current, RetainedCompletion, Http3Engine.putPush, different, DiscardedPush, grantedPushes]
  · simp [current, Http3Engine.putPush]

theorem CompletionLedgerTrace.process_finish_history {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection} {ledger : List SavedReception}
    (trace : CompletionLedgerTrace c (initial c negotiated) events state ledger) (client : c.role = .client)
    {id push : Nat} {row : Stream} (found : state.streams id = some row)
    (finished : FinishablePush row push) {event : Event} (source : PushFinishEvent state event push) :
    let saved : SavedReception := ⟨state.epoch, ⟨push, receivingMeaning row false, true⟩⟩
    (ledgerReceptions (Http3Engine.processFinish c state id row) (saved :: ledger)).Perm
      (saved.reception :: (ledgerReceptions state ledger).filter (fun reception => reception.id != push)) := by
  classical
  dsimp only
  obtain ⟨promise, present, linked, _⟩ := run_push_preparation trace.execution client found finished.1
  let closed : Stream := { row with receivingOpen := false, receiving := { row.receiving with phase := .finished, complete := true } }
  let updated := Http3Engine.putStream state id closed
  let complete := Http3Engine.putPush updated push { promise with delivered := true }
  let saved : SavedReception := ⟨state.epoch, ⟨push, receivingMeaning row false, true⟩⟩
  have validLength : ¬ (row.receiving.phase = .body ∧ ¬ LengthComplete row row.receiving) := by
    rintro ⟨body, incomplete⟩
    exact incomplete (finished.2.2.2 body)
  have effect : Http3Engine.processFinish c state id row =
      Http3Engine.emit complete [] (if row.tunnel then [.tunnelClosed id false] else [.complete id]) := by
    simp [Http3Engine.processFinish, finished.1, finished.2.1, finished.2.2.1, validLength,
      complete, updated, closed, Http3Engine.putStream, present]
  have fresh : ∀ previous ∈ ledger, previous.epoch = updated.epoch → previous.reception.id ≠ push := by
    intro previous member epoch same
    exact trace.no_prior_completion client source ⟨previous, member, epoch, same⟩
  have oldArchive : activeCompleted complete ledger = activeCompleted state ledger :=
    (active_completed_new_delivery updated ledger push _ fresh).trans (active_completed_put_stream state ledger id closed)
  have retained : RetainedCompletion complete push := by
    refine ⟨{ promise with delivered := true }, ?_, rfl, ?_⟩
    · simp [complete, Http3Engine.putPush]
    · have prior := (run_linked_permission trace.execution client).not_discarded present (by simp [linked])
      simpa only [complete, updated, DiscardedPush, grantedPushes, Http3Engine.putPush, Http3Engine.putStream] using prior
  have newArchive : activeCompleted complete (saved :: ledger) = saved.reception :: activeCompleted state ledger := by
    rw [active_completed_cons complete ledger saved rfl retained, oldArchive]
  have liveSame : liveReceptions complete = liveReceptions updated := rfl
  have removal := trace.close_live configuration found finished.2.1 finished.1 closed rfl
  rw [effect]
  change (liveReceptions complete ++ activeCompleted complete (saved :: ledger)).Perm _
  rw [liveSame, newArchive]
  exact List.perm_middle.trans (removal.cons saved.reception)

#print axioms active_completed_new_delivery
#print axioms CompletionLedgerTrace.process_finish_history

end Http3Engine.Refinement
