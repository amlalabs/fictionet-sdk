import Http3EngineSpec.DiscardProvenance

set_option autoImplicit false

/-!
RFC 9114 sections 7.2.7 and 10.5: the client's remembered push permissions
stay within `maximumRememberedPushes` on every run. Admission
(`CanIncreasePush`) reserves every new grant against the limit
(`increasePush_permission_bound`); retirement only removes grants
(`retirePush_permission_bound`); an early-data restart starts from the
initial state, which has none; every other transition leaves the grant list
unchanged (`grantView`).
-/

namespace Http3Engine.Refinement

theorem permissions_of_view {a b : Connection} (same : grantView a = grantView b) :
    a.pushPermissions = b.pushPermissions :=
  congrArg (fun view => view.1.1.2) same

theorem permissions_core {c : Config} {before after : Connection} {event : Event}
    (bounded : before.pushPermissions.length ≤ c.maximumRememberedPushes)
    (transition : CoreStep c before event after) :
    after.pushPermissions.length ≤ c.maximumRememberedPushes := by
  have same {next : Connection} (view : grantView next = grantView before) :
      next.pushPermissions.length ≤ c.maximumRememberedPushes := by
    rw [permissions_of_view view]
    exact bounded
  cases transition with
  | startup => exact same (by rw [grants_flush_feedback, grants_request_startup])
  | openQpack => exact bounded
  | allocate direction => exact same (grants_allocate before direction)
  | abandonAllocation direction id => exact same (grants_abandon_allocation before direction id)
  | retireStream => exact bounded
  | retirePush push => exact Nat.le_trans (retirePush_permission_bound before push) bounded
  | allocated request id => exact same (grants_allocation_complete before request id)
  | allocationFailed request reason => exact same (grants_allocation_failed before request reason)
  | opened request kind id => exact same (by rw [grants_flush_feedback, grants_startup])
  | openFailed request reason => exact same (grants_startup_failed before reason)
  | peerOpen => exact same (grants_peer_open ..)
  | «prefix» => exact same (grants_peer_prefix ..)
  | pushId => exact same (grants_peer_push_id ..)
  | frame => exact same (grants_receive_frame ..)
  | sectionPrefix => exact same (grants_section_prefix ..)
  | sectionRequired => exact same (grants_section_required ..)
  | sectionComplete => exact same (grants_section_complete ..)
  | sectionTooLarge => exact same (grants_section_too_large ..)
  | dataChunk => exact same (grants_receive_frame ..)
  | encoder => exact same (grants_receive_encoder ..)
  | decoder => exact same (grants_receive_decoder ..)
  | malformed => exact same (grants_fault_result ..)
  | finish => exact same (grants_receive_finish ..)
  | reset => exact same (grants_receive_reset ..)
  | stop => exact same (grants_receive_stop ..)
  | ignored => exact same (grants_receive_unknown ..)
  | resume => exact same (grants_resume ..)
  | request => exact same (grants_send_request ..)
  | headers _ _ _ _ _ allowed => exact same (grants_send_headers c allowed)
  | data _ _ _ allowed => exact same (grants_send_data c allowed)
  | finishSending _ _ _ allowed => exact same (grants_finish_sending c allowed)
  | promise => exact same (grants_send_promise ..)
  | openPush => exact bounded
  | increasePush push allowed => exact increasePush_permission_bound allowed
  | cancelPush => exact same (grants_cancel_push ..)
  | cancelReceivedPush => exact same (grants_reject_push ..)
  | cancelRequest => exact same (grants_cancel_stream ..)
  | stopReading _ _ allowed => exact same (grants_stop_reading c allowed)
  | goaway bound =>
    rw [permissions_of_view (grants_send_goaway c before bound)]
    exact bounded
  | encode => exact bounded
  | feedbackOne _ _ allowed => exact same (grants_feedback_one _ allowed)
  | unknownFrame | unknownStream | tick | activity => exact bounded
  | earlyOutcome _ accepted => exact same (grants_early_outcome c before accepted)
  | earlyRestarted => simp [Http3Engine.earlyRestarted, Http3Engine.initial]
  | expirePush =>
    split
    · exact bounded
    · apply same
      rw [grants_cancel_stream]
      rfl
  | excessive | keepalive | idleClose | gracefulClose | abortConnection | transportClosed => exact bounded
  | tunnelFailure => exact same (grants_cancel_stream ..)
  | originInvalid =>
    apply same
    rw [grants_emit]
    exact (grants_fold _ _ _ (fun next value => grants_reject_push c next value)).trans rfl
  | fallback | drain => exact bounded

theorem permissions_result {c : Config} {before after : Connection} {event : Event}
    (bounded : before.pushPermissions.length ≤ c.maximumRememberedPushes)
    (transition : Result c before event after) :
    after.pushPermissions.length ≤ c.maximumRememberedPushes := by
  cases transition with
  | core next core => exact permissions_core bounded core
  | escalate => exact bounded
  | errorResponse next id row status fields sec clean core =>
    rw [permissions_of_view (grants_emit _ _ _), permissions_of_view (grants_after_send_section c _ id sec)]
    have nextBounded := permissions_core bounded core
    exact nextBounded
  | finalInsteadOfContinue next base response id fields sec body core continued baseState accepted =>
    rw [permissions_of_view (grants_complete_response accepted), baseState]
    have nextBounded := permissions_core bounded core
    exact nextBounded
  | otherOversizedStatus next id row status fields sec added core =>
    rw [permissions_of_view (grants_after_send_section c _ id sec)]
    have nextBounded := permissions_core bounded core
    exact nextBounded
  | cancelAfterReset id row error =>
    rw [permissions_of_view (grants_cancel_stream ..), permissions_of_view (grants_receive_reset c before id error)]
    exact bounded

theorem permissions_step {c : Config} {before after : Connection} {event : Event}
    (bounded : before.pushPermissions.length ≤ c.maximumRememberedPushes)
    (transition : Step c before event after) :
    after.pushPermissions.length ≤ c.maximumRememberedPushes := by
  rcases transition with ⟨_, _, result, chosen, outcome, choices, rfl⟩ |
    ⟨lower, upper, input, _, _, _, rfl⟩
  · rw [permissions_of_view (grants_notifications c before chosen).1]
    have nextBounded := permissions_result bounded outcome
    rcases choices with rfl | ⟨_, _, _, _, _, rfl⟩ <;> exact nextBounded
  · exact bounded

theorem permissions_run {c : Config} {before after : Connection} {events : List Event}
    (bounded : before.pushPermissions.length ≤ c.maximumRememberedPushes)
    (execution : Run c before events after) :
    after.pushPermissions.length ≤ c.maximumRememberedPushes := by
  induction execution with
  | nil => exact bounded
  | cons before next after event rest transition tail ih => exact ih (permissions_step bounded transition)

/-- Every state reachable from `initial` keeps at most
`maximumRememberedPushes` push permissions. -/
theorem run_push_permissions {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} (execution : Run c (initial c negotiated) events state) :
    state.pushPermissions.length ≤ c.maximumRememberedPushes :=
  permissions_run (by simp [Http3Engine.initial]) execution

end Http3Engine.Refinement

#print axioms Http3Engine.Refinement.permissions_core
#print axioms Http3Engine.Refinement.permissions_step
#print axioms Http3Engine.Refinement.run_push_permissions
