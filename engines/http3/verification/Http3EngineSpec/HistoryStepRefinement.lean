import Http3EngineSpec.HistoryProtocolAlternatives
import Http3EngineSpec.StepRefinement
import Http3EngineSpec.ArchiveHistoryUpdates
import Http3EngineSpec.DiscardProvenance

namespace Http3Engine.Refinement

open Classical

/-- Receiver and message-sender interpretation with the retained push
history supplied by the execution, rather than an empty snapshot. Local
connection-control and resource-retirement rules are separate obligations. -/
structure ProtocolHistoryStep (c : Config) (before : Connection)
    (history : List Http3Spec.PushReception) (event : Event) (after : Connection) : Prop where
  input : PeerInputHasOctets c before event
  output : QueueEncodable after
  effect :
    (∃ interpreted chosen, ProtocolAlternativeAt c before history event interpreted ∧
      ProtocolWireChoices before interpreted chosen ∧
      withoutNotifications after = withoutNotifications chosen) ∨
    (∃ lower upper, event = .drain lower upper ∧ lower ≤ before.lower.length ∧
      upper ≤ before.upper.length ∧ after.lower = before.lower.drop lower ∧
      withoutNotifications after = withoutNotifications { before with lower := before.lower.drop lower })

theorem run_step_protocol_with_history {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} (negotiation : NegotiatedValid c negotiated)
    {events : List Event} {before after : Connection} {event : Event}
    (execution : Run c (initial c negotiated) events before)
    {history : List Http3Spec.PushReception} (historyValid : ReceivingHistory c before history)
    (step : Step c before event after) : ProtocolHistoryStep c before history event after := by
  refine ⟨step_peer_input_has_octets step,
    (((initial_encoding_state c negotiated).run configuration execution).step configuration step).queued, ?_⟩
  rcases step with ⟨_, _, interpreted, chosen, selected, choices, rfl⟩ |
    ⟨lower, upper, input, lowerBound, upperBound, _, rfl⟩
  · exact Or.inl ⟨interpreted, chosen,
      result_protocol_alternative_with_history configuration negotiation execution historyValid selected,
      wire_choices_protocol choices, close_notifications_protocol_state c before chosen⟩
  · exact Or.inr ⟨lower, upper, input, lowerBound, upperBound, rfl, rfl⟩

theorem CompletionLedgerTrace.protocol_step {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} (negotiation : NegotiatedValid c negotiated)
    {events : List Event} {before after : Connection} {ledger : List SavedReception}
    (trace : CompletionLedgerTrace c (initial c negotiated) events before ledger)
    {event : Event} (step : Step c before event after) :
    ProtocolHistoryStep c before (ledgerReceptions before ledger) event after :=
  run_step_protocol_with_history configuration negotiation trace.execution
    (trace.receiving_history configuration) step

/-- The same saved reception objects are threaded through every protocol
interpretation. A completion records the actual pre-FIN message once; later
steps consult that ledger together with their current live receptions. This
relation contains no engine Step/CoreStep/Result premise. -/
inductive ProtocolHistoryExecution (c : Config) (origin : Connection) :
    List Event → Connection → List SavedReception → Prop where
  | nil : ProtocolHistoryExecution c origin [] origin []
  | append {events before event after ledger next}
      (earlier : ProtocolHistoryExecution c origin events before ledger)
      (interpreted : ProtocolHistoryStep c before (ledgerReceptions before ledger) event after)
      (recorded : RecordCompletion before event ledger next)
      (retained : c.role = .client → before.epoch = after.epoch →
        activeCompleted after ledger = (activeCompleted before ledger).filter
          (fun reception => decide (¬ DiscardedPush after reception.id)))
      (restarted : c.role = .client → before.epoch < after.epoch → activeCompleted after ledger = [])
      (discarded : c.role = .client → before.epoch = after.epoch → ∀ push,
        ¬ DiscardedPush before push → DiscardedPush after push →
        event = .retirePush push ∧ Http3Spec.CanDiscardPush
          { promiseSnapshot c before with receivedPushes := ledgerReceptions before ledger } push)
      (retired : c.role = .client → ∀ push, event = .retirePush push →
        Http3Spec.CanDiscardPush
          { promiseSnapshot c before with receivedPushes := ledgerReceptions before ledger } push ∧
        ledgerReceptions after next = (Http3Spec.discardPush
          { promiseSnapshot c before with receivedPushes := ledgerReceptions before ledger } push).receivedPushes) :
      ProtocolHistoryExecution c origin (events ++ [event]) after next

theorem CompletionLedgerTrace.protocol_execution {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} (negotiation : NegotiatedValid c negotiated)
    {events : List Event} {state : Connection} {ledger : List SavedReception}
    (trace : CompletionLedgerTrace c (initial c negotiated) events state ledger) :
    ProtocolHistoryExecution c (initial c negotiated) events state ledger := by
  induction trace with
  | nil => exact .nil
  | append earlier transition recorded ih =>
      refine .append ih (earlier.protocol_step configuration negotiation transition) recorded
        (fun client epoch => earlier.archive_existing_step client transition recorded epoch)
        (fun client epoch => earlier.archive_old_epoch client epoch) ?_ ?_
      · intro client epoch push fresh discarded
        exact earlier.new_discard_protocol client transition epoch fresh discarded
      · intro client push source
        subst source
        exact earlier.retire_step_history client transition recorded

theorem run_protocol_history_execution {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} (negotiation : NegotiatedValid c negotiated)
    {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state) :
    ∃ ledger, ProtocolHistoryExecution c (initial c negotiated) events state ledger := by
  obtain ⟨ledger, trace⟩ := run_completion_ledger execution
  exact ⟨ledger, trace.protocol_execution configuration negotiation⟩

#print axioms run_step_protocol_with_history
#print axioms CompletionLedgerTrace.protocol_step
#print axioms CompletionLedgerTrace.protocol_execution
#print axioms run_protocol_history_execution

end Http3Engine.Refinement
