import Http3EngineSpec.GrantPeers
import Http3EngineSpec.GrantSending
import Http3EngineSpec.ArchiveHistoryUpdates

namespace Http3Engine.Refinement

theorem core_discard_source {c : Config} {before after : Connection} {event : Event}
    (client : c.role = .client) (transition : CoreStep c before event after)
    (epoch : before.epoch = after.epoch) {push : Nat} (discarded : DiscardedPush after push) :
    DiscardedPush before push ∨ event = .retirePush push := by
  have same {next : Connection} (view : grantView next = grantView before)
      (gone : DiscardedPush next push) : DiscardedPush before push :=
    (discarded_grant_view view push).mp gone
  cases transition with
  | startup => exact Or.inl (same (by rw [grants_flush_feedback, grants_request_startup]) discarded)
  | openQpack => exact Or.inl discarded
  | allocate direction => exact Or.inl (same (grants_allocate before direction) discarded)
  | abandonAllocation direction id => exact Or.inl (same (grants_abandon_allocation before direction id) discarded)
  | retireStream => exact Or.inl discarded
  | retirePush retired =>
    by_cases equal : push = retired
    · exact Or.inr (by rw [equal])
    · left
      exact ⟨discarded.1, fun member => discarded.2
        (List.mem_filter.mpr ⟨member, by simpa using equal⟩)⟩
  | allocated request id => exact Or.inl (same (grants_allocation_complete before request id) discarded)
  | allocationFailed request reason => exact Or.inl (same (grants_allocation_failed before request reason) discarded)
  | opened request kind id => exact Or.inl (same (by rw [grants_flush_feedback, grants_startup]) discarded)
  | openFailed request reason => exact Or.inl (same (grants_startup_failed before reason) discarded)
  | peerOpen id => exact Or.inl (same (grants_peer_open c before id) discarded)
  | «prefix» id kind stop => exact Or.inl (same (grants_peer_prefix c before id kind stop) discarded)
  | pushId id value => exact Or.inl (same (grants_peer_push_id c before id value) discarded)
  | frame => exact Or.inl (same (grants_receive_frame ..) discarded)
  | sectionPrefix => exact Or.inl (same (grants_section_prefix ..) discarded)
  | sectionRequired => exact Or.inl (same (grants_section_required ..) discarded)
  | sectionComplete => exact Or.inl (same (grants_section_complete ..) discarded)
  | sectionTooLarge => exact Or.inl (same (grants_section_too_large ..) discarded)
  | dataChunk => exact Or.inl (same (grants_receive_frame ..) discarded)
  | encoder => exact Or.inl (same (grants_receive_encoder ..) discarded)
  | decoder => exact Or.inl (same (grants_receive_decoder ..) discarded)
  | malformed => exact Or.inl (same (grants_fault_result ..) discarded)
  | finish => exact Or.inl (same (grants_receive_finish ..) discarded)
  | reset => exact Or.inl (same (grants_receive_reset ..) discarded)
  | stop => exact Or.inl (same (grants_receive_stop ..) discarded)
  | ignored => exact Or.inl (same (grants_receive_unknown ..) discarded)
  | resume => exact Or.inl (same (grants_resume ..) discarded)
  | request => exact Or.inl (same (grants_send_request ..) discarded)
  | headers _ _ _ _ _ allowed => exact Or.inl (same (grants_send_headers c allowed) discarded)
  | data _ _ _ allowed => exact Or.inl (same (grants_send_data c allowed) discarded)
  | finishSending _ _ _ allowed => exact Or.inl (same (grants_finish_sending c allowed) discarded)
  | promise parent push fields sec _ allowed =>
    have server := allowed.1
    rw [client] at server
    cases server
  | openPush id push allowed =>
    have server := allowed.1
    rw [client] at server
    cases server
  | increasePush maximum allowed =>
    exact Or.inl ((discarded_increase_push before maximum push allowed.2.2.2.2).mp discarded)
  | cancelPush => exact Or.inl (same (grants_cancel_push ..) discarded)
  | cancelReceivedPush => exact Or.inl (same (grants_reject_push ..) discarded)
  | cancelRequest => exact Or.inl (same (grants_cancel_stream ..) discarded)
  | stopReading _ _ allowed => exact Or.inl (same (grants_stop_reading c allowed) discarded)
  | goaway bound => exact Or.inl ((discarded_grant_view (grants_send_goaway c before bound) push).mp discarded)
  | encode => exact Or.inl discarded
  | feedbackOne _ _ allowed => exact Or.inl (same (grants_feedback_one _ allowed) discarded)
  | unknownFrame | unknownStream | tick | activity => exact Or.inl discarded
  | earlyOutcome _ accepted => exact Or.inl (same (grants_early_outcome c before accepted) discarded)
  | earlyRestarted old next current _ fresh =>
    change before.epoch = next at epoch
    omega
  | expirePush =>
    left
    split at discarded
    · exact discarded
    · apply same ?_ discarded
      rw [grants_cancel_stream]
      rfl
  | excessive | keepalive | idleClose | gracefulClose | abortConnection | transportClosed => exact Or.inl discarded
  | tunnelFailure => exact Or.inl (same (grants_cancel_stream ..) discarded)
  | originInvalid =>
    left
    apply same ?_ discarded
    rw [grants_emit]
    exact (grants_fold _ _ _ (fun next value => grants_reject_push c next value)).trans rfl
  | fallback | drain => exact Or.inl discarded

theorem grants_complete_response {c : Config} {state next : Connection}
    {id : Nat} {fields : List FieldLine} {sec : Section} {body : Bytes}
    (accepted : Http3Engine.completeResponse c state id fields sec body = some next) :
    grantView next = grantView state := by
  unfold Http3Engine.completeResponse at accepted
  cases headers : Http3Engine.sendHeaders c state id fields sec true with
  | none => simp [headers] at accepted
  | some headerState =>
    have headerSame := grants_send_headers c headers
    simp only [headers, Option.bind_eq_bind, Option.bind_some] at accepted
    cases found : headerState.streams id with
    | none => simp [found] at accepted
    | some row =>
      simp only [found, Option.bind_some] at accepted
      split at accepted
      · cases accepted
      · split at accepted
        · exact (grants_finish_sending c accepted).trans headerSame
        · cases data : Http3Engine.sendData c headerState id body with
          | none => simp [data] at accepted
          | some sent =>
            exact (grants_finish_sending c (by simpa only [data, Option.bind_some] using accepted)).trans
              ((grants_send_data c data).trans headerSame)

theorem result_discard_source {c : Config} {before after : Connection} {event : Event}
    (client : c.role = .client) (direction : PushDirection c before) (bounded : PushBound c before)
    (transition : Result c before event after) (epoch : before.epoch = after.epoch)
    {push : Nat} (discarded : DiscardedPush after push) :
    DiscardedPush before push ∨ event = .retirePush push := by
  cases transition with
  | core _ core => exact core_discard_source client core epoch discarded
  | escalate => exact Or.inl discarded
  | errorResponse next id row status fields sec clean core _ _ server =>
    rw [client] at server
    cases server
  | finalInsteadOfContinue next base response id fields sec body core continued baseState accepted =>
    subst base
    have front := PromiseContinuity.core client direction bounded core
    have nextDirection := direction.core core
    have back := PromiseContinuity.completeResponse (state := { next with lower := before.lower })
      client nextDirection accepted
    have nextEpoch : before.epoch = next.epoch := by
      have := front.epoch
      have := back.epoch
      change next.epoch ≤ after.epoch at this
      omega
    have unchanged := grants_complete_response accepted
    have gone : DiscardedPush next push := (discarded_grant_view unchanged push).mp discarded
    exact core_discard_source client core nextEpoch gone
  | otherOversizedStatus next id row status fields sec added core =>
    have front := PromiseContinuity.core client direction bounded core
    have back := PromiseContinuity.afterSendSection c
      { next with lower := before.lower ++ added.map (fun out =>
        if out = .frame id (.headers (literalSection (statusFields 431))) then .frame id (.headers sec) else out) } id sec
    have nextEpoch : before.epoch = next.epoch := by
      have := front.epoch
      have := back.epoch
      dsimp only at this
      omega
    apply core_discard_source client core nextEpoch
    apply (discarded_grant_view (grants_after_send_section c _ id sec) push).mp discarded
  | cancelAfterReset id row error =>
    left
    apply (discarded_grant_view (grants_receive_reset c before id error) push).mp
    exact (discarded_grant_view (grants_cancel_stream ..) push).mp discarded

theorem grants_notifications (c : Config) (before after : Connection) :
    grantView (Http3Engine.closeNotifications c before after) = grantView after ∧
      (Http3Engine.closeNotifications c before after).epoch = after.epoch := by
  classical
  unfold Http3Engine.closeNotifications
  split
  · rename_i closing
    clear closing
    generalize after.streamIds = ids
    induction ids generalizing after with
    | nil => exact ⟨rfl, rfl⟩
    | cons id rest ih =>
      simp only [List.foldl_cons]
      obtain ⟨same, epoch⟩ := ih (match after.streams id with
        | none => after
        | some row => Http3Engine.emit after []
          ((if row.tunnel then [.tunnelClosed id true] else []) ++
            (if c.role = .client ∧ row.kind = .request ∧ row.receiving.complete = false ∧ row.cancellationNotified = false
            then [.cancelled id .general (decide (RetrySafe c row
              (decide (∃ bound, after.peerGoaway = some bound ∧ bound ≤ id))))] else [])))
      constructor
      · exact same.trans (by split <;> rfl)
      · exact epoch.trans (by split <;> rfl)
  · exact ⟨rfl, rfl⟩

theorem step_discard_source {c : Config} {before after : Connection} {event : Event}
    (client : c.role = .client) (direction : PushDirection c before) (bounded : PushBound c before)
    (transition : Step c before event after) (epoch : before.epoch = after.epoch)
    {push : Nat} (discarded : DiscardedPush after push) :
    DiscardedPush before push ∨ event = .retirePush push := by
  rcases transition with ⟨_, _, result, chosen, outcome, choices, rfl⟩ |
    ⟨lower, upper, input, _, _, _, rfl⟩
  · have view := grants_notifications c before chosen
    have chosenGone := (discarded_grant_view view.1 push).mp discarded
    have chosenEpoch := epoch.trans view.2
    rcases choices with rfl | ⟨_, _, _, _, _, rfl⟩
    · exact result_discard_source client direction bounded outcome chosenEpoch chosenGone
    · exact result_discard_source client direction bounded outcome chosenEpoch chosenGone
  · exact Or.inl discarded

theorem step_retire_push_permission {c : Config} {before after : Connection} {push : Nat}
    (transition : Step c before (.retirePush push) after) : PushRetirable c before push := by
  rcases transition with ⟨_, _, _, _, result, _, _⟩ | ⟨_, _, drain, _⟩
  · cases result with
    | core next core => cases core; assumption
    | escalate next _ _ core => cases core; assumption
    | errorResponse next _ _ _ _ _ _ core => cases core; assumption
    | finalInsteadOfContinue next _ _ _ _ _ _ core => cases core; assumption
    | otherOversizedStatus next _ _ _ _ _ _ core => cases core; assumption
    | cancelAfterReset _ _ _ input => cases input
  · cases drain

/-- A completed response can disappear within an epoch only at the actual
retire-push event, whose discard permission follows from its saved FIN. -/
theorem CompletionLedgerTrace.new_discard_protocol {c : Config} {negotiated : Negotiated}
    {events : List Event} {before after : Connection} {ledger : List SavedReception}
    (trace : CompletionLedgerTrace c (initial c negotiated) events before ledger)
    (client : c.role = .client) {event : Event} (transition : Step c before event after)
    (epoch : before.epoch = after.epoch) {push : Nat}
    (fresh : ¬ DiscardedPush before push) (discarded : DiscardedPush after push) :
    event = .retirePush push ∧ Http3Spec.CanDiscardPush
      { promiseSnapshot c before with receivedPushes := ledgerReceptions before ledger } push := by
  have source := (step_discard_source client (run_push_direction trace.execution)
    (run_push_bound trace.execution) transition epoch discarded).resolve_left fresh
  refine ⟨source, ?_⟩
  subst event
  exact trace.retirement_permitted client (step_retire_push_permission transition)

theorem CompletionLedgerTrace.archive_no_retirement {c : Config} {negotiated : Negotiated}
    {events : List Event} {before after : Connection} {ledger nextLedger : List SavedReception}
    (trace : CompletionLedgerTrace c (initial c negotiated) events before ledger)
    (client : c.role = .client) {event : Event} (transition : Step c before event after)
    (recorded : RecordCompletion before event ledger nextLedger) (epoch : before.epoch = after.epoch)
    (notRetired : ∀ push, event ≠ .retirePush push) :
    activeCompleted after ledger = activeCompleted before ledger := by
  classical
  rw [trace.archive_existing_step client transition recorded epoch]
  apply List.filter_eq_self.mpr
  intro reception member
  apply decide_eq_true
  obtain ⟨_, _, _, notDiscarded⟩ := (trace.active_source member).1
  intro discarded
  have source := (step_discard_source client (run_push_direction trace.execution)
    (run_push_bound trace.execution) transition epoch discarded).resolve_left notDiscarded
  exact notRetired reception.id source

theorem CompletionLedgerTrace.retire_step_history {c : Config} {negotiated : Negotiated}
    {events : List Event} {before after : Connection} {ledger nextLedger : List SavedReception}
    (trace : CompletionLedgerTrace c (initial c negotiated) events before ledger)
    (client : c.role = .client) {push : Nat} (transition : Step c before (.retirePush push) after)
    (recorded : RecordCompletion before (.retirePush push) ledger nextLedger) :
    Http3Spec.CanDiscardPush
      { promiseSnapshot c before with receivedPushes := ledgerReceptions before ledger } push ∧
    ledgerReceptions after nextLedger = (Http3Spec.discardPush
      { promiseSnapshot c before with receivedPushes := ledgerReceptions before ledger } push).receivedPushes := by
  have permitted := step_retire_push_permission transition
  refine ⟨trace.retirement_permitted client permitted, ?_⟩
  have same : nextLedger = ledger := by
    cases recorded with
    | idle => rfl
    | finished id stream row source => contradiction
  rw [same, Interface.retirePush_successor transition]
  exact trace.retirement_history client permitted

#print axioms core_discard_source
#print axioms result_discard_source
#print axioms step_discard_source
#print axioms CompletionLedgerTrace.new_discard_protocol
#print axioms CompletionLedgerTrace.archive_no_retirement
#print axioms CompletionLedgerTrace.retire_step_history

end Http3Engine.Refinement
