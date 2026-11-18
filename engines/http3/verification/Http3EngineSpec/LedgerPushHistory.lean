import Http3EngineSpec.CompletionLedger

namespace Http3Engine.Refinement

noncomputable def activeCompleted (state : Connection) (ledger : List SavedReception) :
    List Http3Spec.PushReception := by
  classical
  exact ledger.filterMap fun saved =>
    if saved.epoch = state.epoch ∧ RetainedCompletion state saved.reception.id then
      some saved.reception
    else none

noncomputable def ledgerReceptions (state : Connection) (ledger : List SavedReception) :
    List Http3Spec.PushReception := liveReceptions state ++ activeCompleted state ledger

theorem active_completed_member {state : Connection} {ledger : List SavedReception}
    {reception : Http3Spec.PushReception} :
    reception ∈ activeCompleted state ledger ↔
      ∃ saved ∈ ledger, saved.epoch = state.epoch ∧
        RetainedCompletion state saved.reception.id ∧ saved.reception = reception := by
  classical
  simp only [activeCompleted, List.mem_filterMap]
  constructor
  · rintro ⟨saved, member, read⟩
    split at read
    · rename_i eligible
      exact ⟨saved, member, eligible.1, eligible.2, Option.some.inj read⟩
    · cases read
  · rintro ⟨saved, member, epoch, retained, same⟩
    subst reception
    exact ⟨saved, member, by simp [epoch, retained]⟩

theorem CompletionLedgerTrace.active_source {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} {ledger : List SavedReception}
    (trace : CompletionLedgerTrace c (initial c negotiated) events state ledger)
    {reception : Http3Spec.PushReception} (member : reception ∈ activeCompleted state ledger) :
    RetainedCompletion state reception.id ∧
      HistoricalReception c negotiated events state reception.id reception := by
  obtain ⟨saved, present, epoch, retained, rfl⟩ := active_completed_member.mp member
  exact ⟨retained, (trace.archived saved present).current epoch⟩

theorem CompletionLedgerTrace.active_complete {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} {ledger : List SavedReception}
    (trace : CompletionLedgerTrace c (initial c negotiated) events state ledger) (client : c.role = .client)
    {push : Nat} (retained : RetainedCompletion state push) :
    ∃ reception, reception ∈ activeCompleted state ledger ∧ reception.id = push := by
  obtain ⟨previous, found, delivered, notDiscarded⟩ := retained
  obtain ⟨saved, member, epoch, id⟩ := (trace.delivered client).delivered push previous found delivered
  refine ⟨saved.reception, active_completed_member.mpr ⟨saved, member, epoch, ?_, rfl⟩, id⟩
  rw [id]
  exact ⟨previous, found, delivered, notDiscarded⟩

theorem CompletionLedgerTrace.history_clean {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection} {ledger : List SavedReception}
    (trace : CompletionLedgerTrace c (initial c negotiated) events state ledger) (client : c.role = .client) :
    ∀ reception ∈ ledgerReceptions state ledger,
      (Http3Spec.deferredPushCheck (promiseSnapshot c state).promised reception).1 = [] := by
  intro reception member
  rcases List.mem_append.mp member with live | completed
  · exact run_live_history_clean configuration trace.execution reception live
  · obtain ⟨⟨_, _, _, retained⟩, historical⟩ := trace.active_source completed
    exact historical.clean configuration trace.execution client retained

theorem CompletionLedgerTrace.recorded_history_clean {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection} {ledger : List SavedReception}
    (trace : CompletionLedgerTrace c (initial c negotiated) events state ledger) (client : c.role = .client)
    (push : Nat) (raw : List FieldLine) (repair : Bool) :
    ∀ reception ∈ ledgerReceptions state ledger,
      (Http3Spec.deferredPushCheck (promiseRecorded (promiseSnapshot c state) push raw repair).promised reception).1 = [] := by
  intro reception member
  rcases List.mem_append.mp member with live | completed
  · simpa only [livePromiseSnapshot, recorded_promised_history] using
      run_recorded_history_clean configuration trace.execution push raw repair reception live
  · obtain ⟨⟨_, _, _, retained⟩, historical⟩ := trace.active_source completed
    exact historical.recorded_clean configuration trace.execution client retained push raw repair

theorem CompletionLedgerTrace.live_not_ended {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} {ledger : List SavedReception}
    (trace : CompletionLedgerTrace c (initial c negotiated) events state ledger)
    {id push : Nat} {row : Stream} (found : state.streams id = some row)
    (live : row.receivingOpen = true) (kind : row.kind = .push push) :
    (ledgerReceptions state ledger).any (fun reception => reception.id == push && reception.ended) = false := by
  apply Bool.eq_false_iff.mpr
  intro positive
  obtain ⟨reception, member, selected⟩ := List.any_eq_true.mp positive
  have identified : reception.id = push ∧ reception.ended = true := by simpa using selected
  rcases List.mem_append.mp member with living | completed
  · have quiet := live_receptions_not_ended state reception living
    simp [quiet] at identified
  · obtain ⟨retained, _⟩ := trace.active_source completed
    rw [identified.1] at retained
    obtain ⟨previous, present, delivered, _⟩ := retained
    have client := run_receiving_push_client trace.execution found kind live
    obtain ⟨linkedPush, linkedFound, linked, _⟩ := run_push_preparation trace.execution client found kind
    rw [present] at linkedFound
    cases linkedFound
    have closed := (run_completed_closed trace.execution).closed client present delivered linked found
    simp [live] at closed

/-- A retained completed response keeps the identical saved message under
trace extension. The active criterion uses epoch and retained push
metadata; stream-row retirement cannot change it. -/
theorem active_completed_retained {before after : Connection} {event : Event}
    {ledger next : List SavedReception} (recorded : RecordCompletion before event ledger next)
    (epoch : before.epoch = after.epoch) {reception : Http3Spec.PushReception}
    (member : reception ∈ activeCompleted before ledger)
    (retained : RetainedCompletion after reception.id) : reception ∈ activeCompleted after next := by
  obtain ⟨saved, present, originalEpoch, _, rfl⟩ := active_completed_member.mp member
  exact active_completed_member.mpr
    ⟨saved, recorded.keeps saved present, originalEpoch.trans epoch, retained, rfl⟩

theorem active_completed_retire_stream (state : Connection) (ledger : List SavedReception) (id : Nat) :
    activeCompleted (Http3Engine.retireStream state id) ledger = activeCompleted state ledger := by
  rfl

theorem CompletionLedgerTrace.can_discard {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} {ledger : List SavedReception}
    (trace : CompletionLedgerTrace c (initial c negotiated) events state ledger) (client : c.role = .client)
    {push : Nat} {previous : Push} (found : state.pushes push = some previous)
    (delivered : previous.delivered = true) :
    Http3Spec.CanDiscardPush
      { promiseSnapshot c state with receivedPushes := ledgerReceptions state ledger } push := by
  obtain ⟨reception, member, id⟩ := trace.active_complete client
    (run_retained_completion trace.execution client found delivered)
  have historical := (trace.active_source member).2
  exact ⟨client, reception, List.mem_append_right _ member, id, historical.identity.2⟩

theorem CompletionLedgerTrace.retirement_permitted {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} {ledger : List SavedReception}
    (trace : CompletionLedgerTrace c (initial c negotiated) events state ledger) (client : c.role = .client)
    {push : Nat} (retirable : PushRetirable c state push) :
    Http3Spec.CanDiscardPush
      { promiseSnapshot c state with receivedPushes := ledgerReceptions state ledger } push := by
  obtain ⟨previous, found, completed, _⟩ := retirable
  simp only [client, ite_true] at completed
  exact trace.can_discard client found completed.1

theorem retained_completion_retire_push (state : Connection) (push other : Nat) :
    RetainedCompletion (Http3Engine.retirePush state push) other ↔
      other ≠ push ∧ RetainedCompletion state other := by
  classical
  by_cases same : other = push
  · subst other
    simp [RetainedCompletion, Http3Engine.retirePush]
  · simp [RetainedCompletion, Http3Engine.retirePush, DiscardedPush, grantedPushes, same]

theorem active_completed_retire_push (state : Connection) (ledger : List SavedReception) (push : Nat) :
    activeCompleted (Http3Engine.retirePush state push) ledger =
      (activeCompleted state ledger).filter (fun reception => reception.id != push) := by
  classical
  have time : (Http3Engine.retirePush state push).epoch = state.epoch := rfl
  induction ledger with
  | nil => rfl
  | cons saved rest ih =>
    by_cases same : saved.reception.id = push <;>
      by_cases epoch : saved.epoch = state.epoch <;>
      by_cases retained : RetainedCompletion state saved.reception.id <;>
      simp_all [activeCompleted, retained_completion_retire_push]

theorem run_delivered_live_history_absent {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state) (client : c.role = .client)
    {push : Nat} {previous : Push} (found : state.pushes push = some previous)
    (delivered : previous.delivered = true) :
    (liveReceptions state).filter (fun reception => reception.id != push) = liveReceptions state := by
  apply List.filter_eq_self.mpr
  intro reception member
  obtain ⟨id, row, _, located, live, kind, _, _⟩ := live_receptions_source member
  have different : reception.id ≠ push := by
    intro same
    rw [same] at kind
    obtain ⟨promise, present, linked, _⟩ := run_push_preparation execution client located kind
    rw [found] at present
    cases present
    have closed := (run_completed_closed execution).closed client found delivered linked located
    simp [live] at closed
  simpa using different

theorem CompletionLedgerTrace.retirement_history {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} {ledger : List SavedReception}
    (trace : CompletionLedgerTrace c (initial c negotiated) events state ledger) (client : c.role = .client)
    {push : Nat} (retirable : PushRetirable c state push) :
    ledgerReceptions (Http3Engine.retirePush state push) ledger =
      (Http3Spec.discardPush
        { promiseSnapshot c state with receivedPushes := ledgerReceptions state ledger } push).receivedPushes := by
  obtain ⟨previous, found, completed, _⟩ := retirable
  simp only [client, ite_true] at completed
  change liveReceptions state ++ activeCompleted (Http3Engine.retirePush state push) ledger = _
  rw [active_completed_retire_push]
  simp only [Http3Spec.discardPush, ledgerReceptions, List.filter_append]
  rw [run_delivered_live_history_absent trace.execution client found completed.1]

#print axioms CompletionLedgerTrace.active_complete
#print axioms CompletionLedgerTrace.history_clean
#print axioms CompletionLedgerTrace.recorded_history_clean
#print axioms CompletionLedgerTrace.live_not_ended
#print axioms active_completed_retained
#print axioms active_completed_retire_stream
#print axioms CompletionLedgerTrace.retirement_permitted
#print axioms CompletionLedgerTrace.retirement_history

end Http3Engine.Refinement
