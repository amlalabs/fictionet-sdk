import Http3EngineSpec.CompletionProduced

namespace Http3Engine.Refinement

def ArchivedStatus (state : Connection) (saved : SavedReception) : Prop :=
  saved.epoch ≤ state.epoch ∧ (saved.epoch = state.epoch →
    DiscardedPush state saved.reception.id ∨
      ∃ previous, state.pushes saved.reception.id = some previous ∧ previous.delivered = true)

theorem ArchivedStatus.advance {before after : Connection} {saved : SavedReception}
    (status : ArchivedStatus before saved) (continuity : PromiseContinuity before after) :
    ArchivedStatus after saved := by
  refine ⟨status.1.trans continuity.epoch, ?_⟩
  intro current
  have oldEpoch : saved.epoch = before.epoch := by have := status.1; have := continuity.epoch; omega
  have sameEpoch : before.epoch = after.epoch := oldEpoch.symm.trans current
  rcases status.2 oldEpoch with discarded | ⟨previous, found, delivered⟩
  · exact Or.inl (continuity.discarded sameEpoch saved.reception.id discarded)
  · exact continuity.delivery sameEpoch saved.reception.id previous found delivered

theorem CompletionLedgerTrace.status {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} {ledger : List SavedReception}
    (trace : CompletionLedgerTrace c (initial c negotiated) events state ledger) (client : c.role = .client) :
    ∀ saved ∈ ledger, ArchivedStatus state saved := by
  induction trace with
  | nil => simp
  | @append events before event after ledger next earlier transition recorded ih =>
    have continuity := PromiseContinuity.step client
      (run_push_direction earlier.execution) (run_push_bound earlier.execution) transition
    intro saved member
    cases recorded with
    | idle => exact (ih saved member).advance continuity
    | finished push id row source found valid =>
      rcases List.mem_cons.mp member with equal | previous
      · subst saved
        refine ⟨continuity.epoch, fun _ => Or.inr ?_⟩
        exact step_completion_produced transition (run_push_context earlier.execution) client source
      · exact (ih saved previous).advance continuity

/-- No archived completion can silently lose its engine metadata. In the
current epoch, absence is justified by the actual retirement tombstone. -/
theorem CompletionLedgerTrace.active_iff {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} {ledger : List SavedReception}
    (trace : CompletionLedgerTrace c (initial c negotiated) events state ledger) (client : c.role = .client)
    {saved : SavedReception} (member : saved ∈ ledger) (epoch : saved.epoch = state.epoch) :
    RetainedCompletion state saved.reception.id ↔ ¬ DiscardedPush state saved.reception.id := by
  constructor
  · rintro ⟨_, _, _, notDiscarded⟩; exact notDiscarded
  · intro notDiscarded
    obtain ⟨previous, found, delivered⟩ := ((trace.status client saved member).2 epoch).resolve_left notDiscarded
    exact ⟨previous, found, delivered, notDiscarded⟩

theorem CompletionLedgerTrace.no_prior_completion {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} {ledger : List SavedReception}
    (trace : CompletionLedgerTrace c (initial c negotiated) events state ledger) (client : c.role = .client)
    {event : Event} {push : Nat} (source : PushFinishEvent state event push) :
    ¬ ∃ saved ∈ ledger, saved.epoch = state.epoch ∧ saved.reception.id = push := by
  rintro ⟨saved, member, epoch, identity⟩
  obtain ⟨id, row, located, finishable⟩ := push_finish_event_row source
  obtain ⟨promise, found, linked, _⟩ := run_push_preparation trace.execution client located finishable.1
  have status := (trace.status client saved member).2 epoch
  rw [identity] at status
  rcases status with discarded | ⟨previous, present, delivered⟩
  · exact (run_linked_permission trace.execution client).not_discarded found (by simp [linked]) discarded
  · rw [found] at present
    cases present
    have closed := (run_completed_closed trace.execution).closed client found delivered linked located
    simp [finishable.2.1] at closed

theorem CompletionLedgerTrace.distinct {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} {ledger : List SavedReception}
    (trace : CompletionLedgerTrace c (initial c negotiated) events state ledger) (client : c.role = .client) :
    (ledger.map (fun saved => (saved.epoch, saved.reception.id))).Nodup := by
  induction trace with
  | nil => simp
  | append earlier transition recorded ih =>
    cases recorded with
    | idle => exact ih
    | finished push id row source found valid =>
      apply List.nodup_cons.mpr
      refine ⟨?_, ih⟩
      intro member
      obtain ⟨saved, present, same⟩ := List.mem_map.mp member
      exact earlier.no_prior_completion client source
        ⟨saved, present, congrArg Prod.fst same, congrArg Prod.snd same⟩

#print axioms CompletionLedgerTrace.status
#print axioms CompletionLedgerTrace.active_iff
#print axioms CompletionLedgerTrace.no_prior_completion
#print axioms CompletionLedgerTrace.distinct

end Http3Engine.Refinement
