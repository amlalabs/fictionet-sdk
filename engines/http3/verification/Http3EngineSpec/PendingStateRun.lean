import Http3EngineSpec.PendingStateInput
import Http3EngineSpec.UnknownInput
import Http3EngineSpec.PendingStateSending

namespace Http3Engine.Refinement

variable {c : Config}

theorem PendingState.core {before after : Connection} {event : Event}
    (valid : PendingState before) (transition : CoreStep c before event after) :
    PendingState after := by
  cases transition with
  | startup => exact valid.requestStartup.flushFeedback
  | openQpack kind _ => exact valid.requestCritical kind
  | allocate direction _ => exact valid.allocate direction
  | abandonAllocation direction id _ => exact valid.abandonAllocation direction id
  | retireStream id _ => exact valid.retireStream id
  | retirePush push _ => exact valid.retirePush push
  | allocated request id _ _ _ _ _ _ => exact valid.allocationComplete request id
  | allocationFailed request reason _ _ _ _ => exact valid.allocationFailed request reason
  | opened request kind id _ _ _ _ _ => exact (valid.startup kind id).flushFeedback
  | openFailed request reason _ _ _ => exact valid.startupFailed reason
  | peerOpen id _ _ => exact valid.peerOpen id
  | «prefix» id kind stop _ _ => exact valid.peerPrefix id kind stop
  | pushId id push _ _ => exact valid.peerPushId id push
  | frame id raw limits row duplicates excess repair _ _ _ _ decoded ready =>
      have parsed : decodePeerFrame limits c before row raw =
          .ok (decodedPeerFrame limits c before row raw) := by
        cases result : decodePeerFrame limits c before row raw with
        | error fault => simp [result, Except.toOption] at decoded
        | ok frame => simp [decodedPeerFrame, result, Except.toOption]
      exact valid.receiveFrame id (decodedPeerFrame limits c before row raw) duplicates excess repair
        (decoded_frame_push_bound limits c before row raw _ parsed) ready
  | sectionPrefix id push pfx wire _ => exact valid.receiveSectionPrefix id push pfx wire
  | sectionRequired id push encoded wire _ _ => exact valid.receiveSectionRequired id push encoded wire
  | sectionComplete id head limits bytes duplicates excess repair _ _ _ =>
      exact valid.receiveSectionComplete id (completedPeerSection head limits bytes) duplicates excess repair
  | sectionTooLarge id _ _ _ _ _ _ => exact valid.receiveSectionTooLarge id
  | dataChunk id bytes _ _ ready => exact valid.receiveFrame id (.data bytes) false false false trivial ready
  | encoder id instruction _ => exact valid.receiveEncoder id instruction
  | decoder id instruction _ => exact valid.receiveDecoder id instruction
  | malformed id fault _ escalate => exact valid.faultResult id fault escalate
  | finish id _ => exact valid.receiveFinish id
  | reset id error _ _ => exact valid.receiveReset id error
  | stop id error _ _ => exact valid.receiveStop id error
  | ignored => exact receiveUnknown_preserves _ _ _ valid (valid.connectionError _)
  | resume id duplicates excess repair => exact valid.resume id duplicates excess repair
  | request id target fields sec _ _ => exact valid.sendRequest id target fields sec
  | headers _ _ _ _ _ allowed => exact valid.sendHeaders allowed
  | data _ _ _ allowed => exact valid.sendData allowed
  | finishSending _ _ _ allowed => exact valid.finishSending allowed
  | promise parent push fields sec _ _ => exact valid.sendPromise parent push fields sec
  | openPush id push _ => exact valid.openPush id push
  | increasePush push _ => exact valid.increasePush push
  | cancelPush push _ => exact valid.cancelPush push
  | cancelReceivedPush push _ => exact valid.rejectPush push
  | cancelRequest id error _ => exact valid.cancelStream id error _
  | stopReading _ _ allowed => exact valid.stopReading allowed
  | goaway bound _ => exact valid.sendGoaway bound
  | encode instruction _ table _ => exact valid.encodeInstruction instruction table
  | feedbackOne _ _ allowed => exact valid.feedbackOne _ allowed
  | unknownFrame => exact valid
  | unknownStream id kind bytes error _ => exact valid.openUnknown id kind bytes error
  | tick | activity => exact valid
  | earlyOutcome _ accepted _ _ => exact valid.earlyOutcome accepted
  | earlyRestarted _ epoch _ _ _ _ => exact PendingState.earlyRestarted _ epoch
  | expirePush push row _ _ _ _ =>
      split
      · exact valid
      · exact (valid.putPush push { row with cancelled := true }).cancelStream _ .requestCancelled
  | excessive | keepalive | idleClose | gracefulClose | abortConnection => exact valid
  | transportClosed cause _ => exact valid.providerClosed cause
  | tunnelFailure id _ => exact valid.cancelStream id .connect
  | originInvalid =>
      apply PendingState.emit
      apply PendingState.fold (state := { before with originUsable := false }) valid
      intro next push holds
      exact holds.rejectPush push
  | fallback | drain => exact valid

theorem PendingState.completeResponse {state next : Connection} (valid : PendingState state)
    {id : Nat} {fields : List FieldLine} {sec : Section} {body : Bytes}
    (accepted : Http3Engine.completeResponse c state id fields sec body = some next) :
    PendingState next := by
  unfold Http3Engine.completeResponse at accepted
  cases headers : Http3Engine.sendHeaders c state id fields sec true with
  | none => simp [headers] at accepted
  | some headerState =>
    have headerValid := valid.sendHeaders headers
    simp only [headers, Option.bind_eq_bind, Option.bind_some] at accepted
    cases found : headerState.streams id with
    | none => simp [found] at accepted
    | some row =>
      simp only [found, Option.bind_some] at accepted
      split at accepted
      · cases accepted
      · split at accepted
        · exact headerValid.finishSending accepted
        · cases data : Http3Engine.sendData c headerState id body with
          | none => simp [data] at accepted
          | some sent =>
            exact (headerValid.sendData data).finishSending
              (by simpa only [data, Option.bind_some] using accepted)

theorem PendingState.result {before after : Connection} {event : Event}
    (valid : PendingState before) (transition : Result c before event after) :
    PendingState after := by
  cases transition with
  | core _ step => exact valid.core step
  | escalate => exact valid
  | errorResponse next id row status fields sec clean core _ _ _ _ _ _ _ _ _ _ _ =>
      have nextValid := valid.core core
      apply PendingState.afterSendSection
      exact nextValid
  | finalInsteadOfContinue next base response id fields sec body core continued baseState accepted =>
      have nextValid := valid.core core
      subst base
      exact PendingState.completeResponse (state := { next with lower := before.lower }) nextValid accepted
  | otherOversizedStatus next id row status fields sec added core _ _ _ _ _ _ _ _ =>
      have nextValid := valid.core core
      apply PendingState.afterSendSection
      exact nextValid
  | cancelAfterReset id row error input _ _ _ _ _ _ =>
      exact (valid.receiveReset id error).cancelStream id _ _

theorem PendingState.wireChoices {before result chosen : Connection}
    (valid : PendingState result) (choices : WireChoices before result chosen) :
    PendingState chosen := by
  rcases choices with rfl | ⟨_, _, _, _, _, rfl⟩ <;> exact valid

theorem PendingState.closeNotifications {after : Connection} (valid : PendingState after)
    (before : Connection) : PendingState (Http3Engine.closeNotifications c before after) := by
  classical
  unfold Http3Engine.closeNotifications
  split
  · apply valid.fold
    intro next id good
    split <;> exact good
  · exact valid

theorem PendingState.step {before after : Connection} {event : Event}
    (valid : PendingState before) (transition : Step c before event after) : PendingState after := by
  rcases transition with ⟨_, _, intermediate, chosen, result, choices, rfl⟩ |
    ⟨lower, upper, _, _, _, _, rfl⟩
  · exact ((valid.result result).wireChoices choices).closeNotifications before
  · exact valid

theorem PendingState.run {before after : Connection} {events : List Event}
    (valid : PendingState before) (execution : Run c before events after) : PendingState after := by
  induction execution with
  | nil => exact valid
  | cons before next final event rest transition tail ih => exact ih (valid.step transition)

/-- Actual execution owns only the ordered pending forms: one field frame
and optional FIN, or one incremental prefix stage. The shape, receiving
direction, stream kind, and saved push-ID bounds are derived from Run. -/
theorem run_pending_state {negotiated : Negotiated}
    {events : List Event} {after : Connection}
    (execution : Run c (initial c negotiated) events after) : PendingState after :=
  (PendingState.initial c negotiated).run execution

#print axioms PendingState.core
#print axioms PendingState.step
#print axioms run_pending_state

end Http3Engine.Refinement
