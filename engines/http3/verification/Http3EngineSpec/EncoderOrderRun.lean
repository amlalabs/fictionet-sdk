import Http3EngineSpec.DiscardProvenance
import Http3EngineSpec.UnknownInput
import Http3EngineSpec.EncoderTableOrder

namespace Http3Engine.Refinement

theorem encoder_order_core {c : Config} {before after : Connection} {event : Event}
    (valid : TableOrder before.qpack.encoding) (transition : CoreStep c before event after) :
    TableOrder after.qpack.encoding := by
  have same {next : Connection} (view : grantView next = grantView before) :
      TableOrder next.qpack.encoding := (encoder_local_state view).symm ▸ valid
  cases transition with
  | startup => exact same (by rw [grants_flush_feedback, grants_request_startup])
  | openQpack => exact valid
  | allocate direction => exact same (grants_allocate before direction)
  | abandonAllocation direction id => exact same (grants_abandon_allocation before direction id)
  | retireStream | retirePush => exact valid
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
  | ignored => exact receiveUnknown_preserves (P := fun s => TableOrder s.qpack.encoding) _ _ _ valid valid
  | resume => exact same (grants_resume ..)
  | request => exact same (grants_send_request ..)
  | headers _ _ _ _ _ allowed => exact same (grants_send_headers c allowed)
  | data _ _ _ allowed => exact same (grants_send_data c allowed)
  | finishSending _ _ _ allowed => exact same (grants_finish_sending c allowed)
  | promise => exact same (grants_send_promise ..)
  | openPush | increasePush => exact valid
  | cancelPush => exact same (grants_cancel_push ..)
  | cancelReceivedPush => exact same (grants_reject_push ..)
  | cancelRequest => exact same (grants_cancel_stream ..)
  | stopReading _ _ allowed => exact same (grants_stop_reading c allowed)
  | goaway bound =>
    rw [encoder_local_state (grants_send_goaway c before bound)]
    exact valid
  | encode instruction source next allowed => exact valid.applyEncoder allowed.2.1
  | feedbackOne _ _ allowed => exact same (grants_feedback_one _ allowed)
  | unknownFrame | unknownStream | tick | activity => exact valid
  | earlyOutcome _ accepted => exact same (grants_early_outcome c before accepted)
  | earlyRestarted => exact TableOrder.empty
  | expirePush =>
    split
    · exact valid
    · apply same
      rw [grants_cancel_stream]
      rfl
  | excessive | keepalive | idleClose | gracefulClose | abortConnection | transportClosed => exact valid
  | tunnelFailure => exact same (grants_cancel_stream ..)
  | originInvalid =>
    apply same
    rw [grants_emit]
    exact (grants_fold _ _ _ (fun next value => grants_reject_push c next value)).trans rfl
  | fallback | drain => exact valid

theorem encoder_order_result {c : Config} {before after : Connection} {event : Event}
    (valid : TableOrder before.qpack.encoding) (transition : Result c before event after) :
    TableOrder after.qpack.encoding := by
  cases transition with
  | core next core => exact encoder_order_core valid core
  | escalate => exact valid
  | errorResponse next id row status fields sec clean core =>
    have nextValid := encoder_order_core valid core
    change TableOrder (Http3Engine.afterSendSection c { next with lower := before.lower } id sec).qpack.encoding
    rw [encoder_local_state (grants_after_send_section c _ id sec)]
    exact nextValid
  | finalInsteadOfContinue next base response id fields sec body core continued baseState accepted =>
    have nextValid := encoder_order_core valid core
    rw [encoder_local_state (grants_complete_response accepted), baseState]
    exact nextValid
  | otherOversizedStatus next id row status fields sec added core =>
    have nextValid := encoder_order_core valid core
    rw [encoder_local_state (grants_after_send_section c _ id sec)]
    exact nextValid
  | cancelAfterReset id row error =>
    rw [encoder_local_state (grants_cancel_stream ..), encoder_local_state (grants_receive_reset c before id error)]
    exact valid

theorem encoder_order_step {c : Config} {before after : Connection} {event : Event}
    (valid : TableOrder before.qpack.encoding) (transition : Step c before event after) :
    TableOrder after.qpack.encoding := by
  rcases transition with ⟨_, _, result, chosen, outcome, choices, rfl⟩ |
    ⟨lower, upper, input, _, _, _, rfl⟩
  · rw [encoder_local_state (grants_notifications c before chosen).1]
    have nextValid := encoder_order_result valid outcome
    rcases choices with rfl | ⟨_, _, _, _, _, rfl⟩ <;> exact nextValid
  · exact valid

theorem encoder_order_run {c : Config} {before after : Connection} {events : List Event}
    (valid : TableOrder before.qpack.encoding) (execution : Run c before events after) :
    TableOrder after.qpack.encoding := by
  induction execution with
  | nil => exact valid
  | cons before next after event rest transition tail ih => exact ih (encoder_order_step valid transition)

theorem run_encoder_table_order {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} (execution : Run c (initial c negotiated) events state) :
    TableOrder state.qpack.encoding := encoder_order_run TableOrder.empty execution

#print axioms encoder_order_core
#print axioms encoder_order_step
#print axioms run_encoder_table_order

end Http3Engine.Refinement
