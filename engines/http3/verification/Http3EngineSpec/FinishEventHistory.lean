import Http3EngineSpec.FinishHistoryUpdates
import Http3EngineSpec.AbortHistoryUpdates

namespace Http3Engine.Refinement

theorem process_finish_effect {c : Config} {state : Connection} {id push : Nat} {row : Stream}
    (finished : FinishablePush row push) {promise : Push} (present : state.pushes push = some promise) :
    Http3Engine.processFinish c state id row =
      Http3Engine.emit (Http3Engine.putPush (Http3Engine.putStream state id
        { row with receivingOpen := false, receiving := { row.receiving with phase := .finished, complete := true } })
        push { promise with delivered := true }) []
        (if row.tunnel then [.tunnelClosed id false] else [.complete id]) := by
  classical
  have validLength : ¬ (row.receiving.phase = .body ∧ ¬ LengthComplete row row.receiving) := by
    rintro ⟨body, incomplete⟩
    exact incomplete (finished.2.2.2 body)
  simp [Http3Engine.processFinish, finished.1, finished.2.1, finished.2.2.1, validLength,
    Http3Engine.putStream, present]

theorem CompletionLedgerTrace.complete_live {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection} {ledger : List SavedReception}
    (trace : CompletionLedgerTrace c (initial c negotiated) events state ledger) (client : c.role = .client)
    {id push : Nat} {row : Stream} (found : state.streams id = some row)
    (live : row.receivingOpen = true) (kind : row.kind = .push push)
    {event : Event} (source : PushFinishEvent state event push)
    {promise : Push} (present : state.pushes push = some promise)
    (next : Stream) (closed : next.receivingOpen = false) :
    let saved : SavedReception := ⟨state.epoch, ⟨push, receivingMeaning row false, true⟩⟩
    (ledgerReceptions (Http3Engine.putPush (Http3Engine.putStream state id next) push
      { promise with delivered := true }) (saved :: ledger)).Perm
      (saved.reception :: (ledgerReceptions state ledger).filter (fun reception => reception.id != push)) := by
  classical
  dsimp only
  obtain ⟨actual, located, linked, _⟩ := run_push_preparation trace.execution client found kind
  have equal : actual = promise := Option.some.inj (located.symm.trans present)
  subst actual
  let updated := Http3Engine.putStream state id next
  let complete := Http3Engine.putPush updated push { promise with delivered := true }
  let saved : SavedReception := ⟨state.epoch, ⟨push, receivingMeaning row false, true⟩⟩
  have fresh : ∀ previous ∈ ledger, previous.epoch = updated.epoch → previous.reception.id ≠ push := by
    intro previous member epoch same
    exact trace.no_prior_completion client source ⟨previous, member, epoch, same⟩
  have oldArchive : activeCompleted complete ledger = activeCompleted state ledger :=
    (active_completed_new_delivery updated ledger push _ fresh).trans (active_completed_put_stream state ledger id next)
  have retained : RetainedCompletion complete push := by
    refine ⟨{ promise with delivered := true }, ?_, rfl, ?_⟩
    · simp [complete, Http3Engine.putPush]
    · have prior := (run_linked_permission trace.execution client).not_discarded present (by simp [linked])
      simpa only [complete, updated, DiscardedPush, grantedPushes, Http3Engine.putPush, Http3Engine.putStream] using prior
  have newArchive : activeCompleted complete (saved :: ledger) = saved.reception :: activeCompleted state ledger := by
    rw [active_completed_cons complete ledger saved rfl retained, oldArchive]
  have liveSame : liveReceptions complete = liveReceptions updated := rfl
  have removal := trace.close_live configuration found live kind next closed
  change (liveReceptions complete ++ activeCompleted complete (saved :: ledger)).Perm _
  rw [liveSame, newArchive]
  exact List.perm_middle.trans (removal.cons saved.reception)

theorem CompletionLedgerTrace.immediate_finish_history {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection} {ledger : List SavedReception}
    (trace : CompletionLedgerTrace c (initial c negotiated) events state ledger) (client : c.role = .client)
    {id push : Nat} {row : Stream} (found : state.streams id = some row)
    (pending : row.pending = []) (finished : FinishablePush row push) :
    let saved : SavedReception := ⟨state.epoch, ⟨push, receivingMeaning row false, true⟩⟩
    (ledgerReceptions (Http3Engine.receiveFinish c state id) (saved :: ledger)).Perm
      (saved.reception :: (ledgerReceptions state ledger).filter (fun reception => reception.id != push)) := by
  have source : PushFinishEvent state (.finish id) push := ⟨row, found, pending, finished⟩
  simpa only [Http3Engine.receiveFinish, found, finished.2.1, Bool.true_eq_false, ↓reduceIte,
    pending, List.any_nil, Bool.false_eq_true, List.isEmpty_nil] using
    trace.process_finish_history configuration client found finished source

theorem CompletionLedgerTrace.resumed_finish_history {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection} {ledger : List SavedReception}
    (trace : CompletionLedgerTrace c (initial c negotiated) events state ledger) (client : c.role = .client)
    {id push : Nat} {row : Stream} {rest : List Pending} (found : state.streams id = some row)
    (pending : row.pending = .finish :: rest) (dependencies : DependenciesPresent state row)
    (ready : PushReady state row) (finished : FinishablePush row push) (duplicates excess repair : Bool) :
    let saved : SavedReception := ⟨state.epoch, ⟨push, receivingMeaning row false, true⟩⟩
    (ledgerReceptions (Http3Engine.resume c state id duplicates excess repair) (saved :: ledger)).Perm
      (saved.reception :: (ledgerReceptions state ledger).filter (fun reception => reception.id != push)) := by
  classical
  have source : PushFinishEvent state (.resume id duplicates excess repair) push := ⟨row, rest, found, pending, dependencies, ready, finished⟩
  obtain ⟨promise, present, _, _⟩ := run_push_preparation trace.execution client found finished.1
  let closed : Stream := { row with pending := rest, receivingOpen := false, receiving := { row.receiving with phase := .finished, complete := true } }
  have result := trace.complete_live configuration client found finished.2.1 finished.1 source present closed rfl
  have listed := (((initial_encoding_state c negotiated).run configuration trace.execution).streamCatalog id).mpr ⟨row, found⟩
  have overwritten : Http3Engine.putStream (Http3Engine.putStream state id { row with pending := rest }) id
      { row with pending := rest, receivingOpen := false, receiving := { row.receiving with phase := .finished, complete := true } } =
      Http3Engine.putStream state id closed := by
    simp only [Http3Engine.putStream, listed, ↓reduceIte, closed]
    congr 1
    funext other
    by_cases equal : other = id <;> simp [equal]
  have effect : Http3Engine.resume c state id duplicates excess repair =
      Http3Engine.emit (Http3Engine.putPush (Http3Engine.putStream state id closed) push { promise with delivered := true })
        [] (if row.tunnel then [.tunnelClosed id false] else [.complete id]) := by
    simp only [Http3Engine.resume, found, dependencies, ready, not_true_eq_false, or_self, ↓reduceIte, pending]
    rw [process_finish_effect (show FinishablePush { row with pending := rest } push from finished)
      (show (Http3Engine.putStream state id { row with pending := rest }).pushes push = some promise from present)]
    rw [overwritten]
  rw [effect]
  exact result

#print axioms CompletionLedgerTrace.complete_live
#print axioms CompletionLedgerTrace.immediate_finish_history
#print axioms CompletionLedgerTrace.resumed_finish_history

end Http3Engine.Refinement
