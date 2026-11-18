import Http3EngineSpec.ReceivingInput
import Http3EngineSpec.UnknownInput
import Http3EngineSpec.ReceivingSending
import Http3EngineSpec.ReceivingPeers

namespace Http3Engine.Refinement

theorem ReceivingState.core {c : Config} {before after : Connection} {event : Event}
    (valid : ReceivingState before) (transition : CoreStep c before event after) :
    ReceivingState after := by
  cases transition with
  | startup => exact valid.requestStartup.flushFeedback
  | openQpack kind _ => exact valid.requestCritical kind
  | allocate direction _ => exact valid.allocate direction
  | abandonAllocation direction id _ => exact valid.abandonAllocation direction id
  | retireStream id _ => exact valid.retireStream id
  | retirePush push _ => exact valid.retirePush push
  | allocated request id _ _ _ _ _ _ => exact valid.allocationComplete request id
  | allocationFailed request reason _ _ _ _ => exact valid.allocationFailed request reason
  | opened request kind id _ _ _ _ _ => exact (valid.startup c kind id).flushFeedback
  | openFailed request reason _ _ _ => exact valid.startupFailed reason
  | peerOpen id _ _ => exact valid.peerOpen c id
  | «prefix» id kind stop _ _ => exact valid.peerPrefix c id kind stop
  | pushId id push _ _ => exact valid.peerPushId c id push
  | frame id raw limits row duplicates excess repair _ _ _ _ _ _ =>
      exact valid.receiveFrame c id (decodedPeerFrame limits c before row raw) duplicates excess repair
  | sectionPrefix id push pfx _ _ => exact valid.receiveSectionPrefix c id push pfx
  | sectionRequired id push encoded _ _ _ => exact valid.receiveSectionRequired c id push encoded
  | sectionComplete id head limits bytes duplicates excess repair _ _ _ =>
      exact valid.receiveSectionComplete c id (completedPeerSection head limits bytes) duplicates excess repair
  | sectionTooLarge id _ _ _ _ _ _ => exact valid.receiveSectionTooLarge c id
  | dataChunk id bytes _ _ _ => exact valid.receiveFrame c id (.data bytes) false false false
  | encoder id instruction _ => exact valid.receiveEncoder c id instruction
  | decoder id instruction _ => exact valid.receiveDecoder id instruction
  | malformed id fault _ escalate => exact valid.faultResult c id fault escalate
  | finish id _ => exact valid.receiveFinish c id
  | reset id error _ _ => exact valid.receiveReset c id error
  | stop id error _ _ => exact valid.receiveStop c id error
  | ignored => exact receiveUnknown_preserves _ _ _ valid (valid.connectionError _)
  | resume id duplicates excess repair => exact valid.resume c id duplicates excess repair
  | request id target fields sec _ _ => exact valid.sendRequest c id target fields sec
  | headers _ _ _ _ _ allowed => exact valid.sendHeaders allowed
  | data _ _ _ allowed => exact valid.sendData allowed
  | finishSending _ _ _ allowed => exact valid.finishSending allowed
  | promise parent push fields sec _ _ => exact valid.sendPromise c parent push fields sec
  | openPush id push _ => exact valid.openPush id push
  | increasePush push _ => exact valid.increasePush push
  | cancelPush push _ => exact valid.cancelPush c push
  | cancelReceivedPush push _ => exact valid.rejectPush c push
  | cancelRequest id error _ => exact valid.cancelStream c id error _
  | stopReading _ _ allowed => exact valid.stopReading allowed
  | goaway bound _ => exact valid.sendGoaway c bound
  | encode instruction _ table _ => exact valid.encodeInstruction instruction table
  | feedbackOne _ _ allowed => exact valid.feedbackOne _ allowed
  | unknownFrame => exact valid
  | unknownStream id kind bytes error _ => exact valid.openUnknown id kind bytes error
  | tick | activity => exact valid
  | earlyOutcome _ accepted _ _ => exact valid.earlyOutcome c accepted
  | earlyRestarted _ epoch _ _ _ _ => exact ReceivingState.earlyRestarted c _ epoch
  | expirePush push row _ _ _ _ =>
      split
      · exact valid
      · exact (valid.putPush push { row with cancelled := true }).cancelStream c _ .requestCancelled
  | excessive | keepalive | idleClose | gracefulClose | abortConnection => exact valid
  | transportClosed cause _ => exact valid.providerClosed c cause
  | tunnelFailure id _ => exact valid.cancelStream c id .connect
  | originInvalid =>
      apply ReceivingState.emit
      apply ReceivingState.fold (state := { before with originUsable := false }) valid
      intro next push holds
      exact holds.rejectPush c push
  | fallback | drain => exact valid

theorem ReceivingState.completeResponse {state next : Connection} (valid : ReceivingState state)
    {c : Config} {id : Nat} {fields : List FieldLine} {sec : Section} {body : Bytes}
    (accepted : Http3Engine.completeResponse c state id fields sec body = some next) :
    ReceivingState next := by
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

theorem ReceivingState.result {c : Config} {before after : Connection} {event : Event}
    (valid : ReceivingState before) (transition : Result c before event after) :
    ReceivingState after := by
  cases transition with
  | core _ step => exact valid.core step
  | escalate => exact valid
  | errorResponse next id row status fields sec clean core _ _ _ _ _ _ _ _ _ _ _ =>
      have nextValid := valid.core core
      apply ReceivingState.afterSendSection
      exact nextValid
  | finalInsteadOfContinue next base response id fields sec body core continued baseState accepted =>
      have nextValid := valid.core core
      subst base
      exact ReceivingState.completeResponse (state := { next with lower := before.lower }) nextValid accepted
  | otherOversizedStatus next id row status fields sec added core _ _ _ _ _ _ _ _ =>
      have nextValid := valid.core core
      apply ReceivingState.afterSendSection
      exact nextValid
  | cancelAfterReset id row error input _ _ _ _ _ _ =>
      exact (valid.receiveReset c id error).cancelStream c id _ _

theorem ReceivingState.wireChoices {before result chosen : Connection}
    (valid : ReceivingState result) (choices : WireChoices before result chosen) :
    ReceivingState chosen := by
  rcases choices with rfl | ⟨_, _, _, _, _, rfl⟩ <;> exact valid

theorem ReceivingState.closeNotifications {after : Connection} (valid : ReceivingState after)
    (c : Config) (before : Connection) : ReceivingState (Http3Engine.closeNotifications c before after) := by
  classical
  unfold Http3Engine.closeNotifications
  split
  · apply valid.fold
    intro next id good
    split <;> exact good
  · exact valid

theorem ReceivingState.step {c : Config} {before after : Connection} {event : Event}
    (valid : ReceivingState before) (transition : Step c before event after) : ReceivingState after := by
  rcases transition with ⟨_, _, intermediate, chosen, result, choices, rfl⟩ |
    ⟨lower, upper, _, _, _, _, rfl⟩
  · exact ((valid.result result).wireChoices choices).closeNotifications c before
  · exact valid

theorem ReceivingState.run {c : Config} {before after : Connection} {events : List Event}
    (valid : ReceivingState before) (execution : Run c before events after) : ReceivingState after := by
  induction execution with
  | nil => exact valid
  | cons before next final event rest transition tail ih => exact ih (valid.step transition)

/-- Every retained receiving declaration in an actual run came from the
shared HTTP field interpretation; callers need not assume cache consistency. -/
theorem run_received_declaration {c : Config} {negotiated : Negotiated}
    {events : List Event} {after : Connection}
    (execution : Run c (initial c negotiated) events after) : ReceivingState after :=
  (initial_receiving_state c negotiated).run execution

theorem run_messageData_protocol {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} (execution : Run c (initial c negotiated) events state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (interim : Bool) (kind : Http3Spec.MsgKind) (bytes : Bytes) :
    DataRefines c state id row interim kind bytes (messageData c state id row bytes) :=
  messageData_protocol c state id row interim kind bytes (run_received_declaration execution id row found)

#print axioms ReceivingState.core
#print axioms ReceivingState.step
#print axioms run_received_declaration
#print axioms run_messageData_protocol

end Http3Engine.Refinement
