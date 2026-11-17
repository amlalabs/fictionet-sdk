import Http3EngineSpec.LedgerPushHistory
import Http3EngineSpec.MessageHistoryLifting

namespace Http3Engine.Refinement

/-- The observations required when a protocol verdict consults retained
push receptions. These facts concern real messages and their declarations;
they do not assert that an engine transition is protocol-allowed. -/
structure ReceivingHistory (c : Config) (state : Connection)
    (history : List Http3Spec.PushReception) : Prop where
  current : c.role = .client → ∀ reception ∈ history,
    (Http3Spec.deferredPushCheck (promiseSnapshot c state).promised reception).1 = []
  recorded : c.role = .client → ∀ push raw recover, ∀ reception ∈ history,
    (Http3Spec.deferredPushCheck (promiseRecorded (promiseSnapshot c state) push raw recover).promised reception).1 = []
  unended : ∀ id push row, state.streams id = some row → row.receivingOpen = true → row.kind = .push push →
    history.any (fun reception => reception.id == push && reception.ended) = false

theorem CompletionLedgerTrace.receiving_history {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection} {ledger : List SavedReception}
    (trace : CompletionLedgerTrace c (initial c negotiated) events state ledger) :
    ReceivingHistory c state (ledgerReceptions state ledger) := by
  refine ⟨trace.history_clean configuration, ?_, ?_⟩
  · intro client push raw recover
    exact trace.recorded_history_clean configuration client push raw recover
  · intro id push row found live kind
    exact trace.live_not_ended found live kind

theorem receiving_stream_message_state (c : Config) (id : Nat) (row : Stream) (interim : Bool)
    (message : row.kind = .request ∨ ∃ push, row.kind = .push push) :
    Http3Spec.MessageState (receivingStream c id row (receivingMeaning row interim)) := by
  rcases message with request | ⟨push, kind⟩
  · cases role : c.role <;> simp [receivingStream, request, role, Http3Spec.MessageState]
  · simp [receivingStream, kind, Http3Spec.MessageState]

theorem ReceivingHistory.message_unended {c : Config} {state : Connection}
    {history : List Http3Spec.PushReception} (valid : ReceivingHistory c state history)
    {id : Nat} {row : Stream} (found : state.streams id = some row) (live : row.receivingOpen = true)
    (message : row.kind = .request ∨ ∃ push, row.kind = .push push) (interim : Bool) :
    ∀ push, Http3Spec.messagePushId (receivingStream c id row (receivingMeaning row interim)) = some push →
      history.any (fun reception => reception.id == push && reception.ended) = false := by
  intro push identified
  rcases message with request | ⟨actual, kind⟩
  · cases role : c.role <;> simp [receivingStream, request, role, Http3Spec.messagePushId] at identified
  · have same : actual = push := by simpa only [receivingStream, kind, Http3Spec.messagePushId, Option.some.injEq] using identified
    subst actual
    exact valid.unended id push row found live kind

/-- Restore retained completed responses and all other live pushes to a
full protocol message verdict. The live stream's cache consistency and the
absence of an earlier completion come from the actual run and ledger. -/
theorem run_message_history_allowed {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    {history : List Http3Spec.PushReception} (historyValid : ReceivingHistory c state history)
    {id : Nat} {row : Stream} (found : state.streams id = some row) (live : row.receivingOpen = true)
    (message : row.kind = .request ∨ ∃ push, row.kind = .push push) (interim : Bool)
    (event : Http3Spec.Event) (input : Http3Spec.MessageInput event) (notPromise : Http3Spec.NotPromiseInput event)
    (outcome : Http3Spec.Outcome)
    (simple : outcome = .ok ∨ (∃ code, outcome = .connError code) ∨ ∃ code, outcome = .streamError code)
    (allowed : Http3Spec.Allowed
      (Http3Spec.step (promiseSnapshot c state) (receivingStream c id row (receivingMeaning row interim)) event) outcome) :
    Http3Spec.Allowed (Http3Spec.step { promiseSnapshot c state with receivedPushes := history }
      (receivingStream c id row (receivingMeaning row interim)) event) outcome := by
  apply Http3Spec.message_step_history_allowed (promiseSnapshot c state) history _ event outcome
    (receiving_stream_message_state c id row interim message) input notPromise
    (run_receiving_refresh configuration execution found live message interim)
    (historyValid.message_unended found live message interim) simple
  exact allowed

#print axioms CompletionLedgerTrace.receiving_history
#print axioms ReceivingHistory.message_unended
#print axioms run_message_history_allowed

end Http3Engine.Refinement
