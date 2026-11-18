import Http3EngineSpec.PushBoundPeers
import Http3EngineSpec.UnknownInput
import Http3EngineSpec.PushBoundSending

namespace Http3Engine.Refinement

theorem PushBound.core {c : Config} {before after : Connection} {event : Event}
    (valid : PushBound c before) (transition : CoreStep c before event after) :
    PushBound c after := by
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
  | frame id raw limits row duplicates excess repair _ _ _ _ _ _ =>
      exact valid.receiveFrame id (decodedPeerFrame limits c before row raw) duplicates excess repair
  | sectionPrefix id push pfx _ _ => exact valid.receiveSectionPrefix id push pfx
  | sectionRequired id push encoded _ _ _ => exact valid.receiveSectionRequired id push encoded
  | sectionComplete id head limits bytes duplicates excess repair _ _ _ =>
      exact valid.receiveSectionComplete id (completedPeerSection head limits bytes) duplicates excess repair
  | sectionTooLarge id _ _ _ _ _ _ => exact valid.receiveSectionTooLarge id
  | dataChunk id bytes _ _ _ => exact valid.receiveFrame id (.data bytes) false false false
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
  | openPush id push admitted => exact PushBound.openPush before id push admitted.1
  | increasePush push admitted => exact valid.increasePush push admitted.2.2.2.2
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
  | earlyOutcome _ accepted pending _ => exact valid.earlyOutcome accepted pending.2
  | earlyRestarted _ epoch _ _ _ _ => exact PushBound.earlyRestarted c _ epoch
  | expirePush push row found _ _ _ =>
      split
      · exact valid
      · exact (valid.putPushSame push { row with cancelled := true } (by simp [found])).cancelStream _ .requestCancelled
  | excessive | keepalive | idleClose | gracefulClose | abortConnection => exact valid
  | transportClosed cause _ => exact valid.providerClosed cause
  | tunnelFailure id _ => exact valid.cancelStream id .connect
  | originInvalid =>
      apply PushBound.emit
      apply PushBound.fold (state := { before with originUsable := false }) valid
      intro next push holds
      exact holds.rejectPush push
  | fallback | drain => exact valid

theorem PushBound.completeResponse {c : Config} {state next : Connection} (valid : PushBound c state)
    {id : Nat} {fields : List FieldLine} {sec : Section} {body : Bytes}
    (accepted : Http3Engine.completeResponse c state id fields sec body = some next) :
    PushBound c next := by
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

theorem PushBound.result {c : Config} {before after : Connection} {event : Event}
    (valid : PushBound c before) (transition : Result c before event after) :
    PushBound c after := by
  cases transition with
  | core _ step => exact valid.core step
  | escalate => exact valid
  | errorResponse next id row status fields sec clean core _ _ _ _ _ _ _ _ _ _ _ =>
      have nextValid := valid.core core
      apply PushBound.afterSendSection
      exact nextValid
  | finalInsteadOfContinue next base response id fields sec body core continued baseState accepted =>
      have nextValid := valid.core core
      subst base
      exact PushBound.completeResponse (state := { next with lower := before.lower }) nextValid accepted
  | otherOversizedStatus next id row status fields sec added core _ _ _ _ _ _ _ _ =>
      have nextValid := valid.core core
      apply PushBound.afterSendSection
      exact nextValid
  | cancelAfterReset id row error input _ _ _ _ _ _ =>
      exact (valid.receiveReset id error).cancelStream id _ _

theorem PushBound.wireChoices {c : Config} {before result chosen : Connection}
    (valid : PushBound c result) (choices : WireChoices before result chosen) :
    PushBound c chosen := by
  rcases choices with rfl | ⟨_, _, _, _, _, rfl⟩ <;> exact valid

theorem PushBound.closeNotifications {c : Config} {after : Connection} (valid : PushBound c after)
    (before : Connection) : PushBound c (Http3Engine.closeNotifications c before after) := by
  classical
  unfold Http3Engine.closeNotifications
  split
  · apply valid.fold
    intro next id good
    split <;> exact good
  · exact valid

theorem PushBound.step {c : Config} {before after : Connection} {event : Event}
    (valid : PushBound c before) (transition : Step c before event after) : PushBound c after := by
  rcases transition with ⟨_, _, intermediate, chosen, result, choices, rfl⟩ |
    ⟨lower, upper, _, _, _, _, rfl⟩
  · exact ((valid.result result).wireChoices choices).closeNotifications before
  · exact valid

theorem PushBound.run {c : Config} {before after : Connection} {events : List Event}
    (valid : PushBound c before) (execution : Run c before events after) : PushBound c after := by
  induction execution with
  | nil => exact valid
  | cons before next final event rest transition tail ih => exact ih (valid.step transition)

theorem run_push_bound {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state) : PushBound c state :=
  (initial_push_bound c negotiated).run execution

theorem run_push_history {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state) (client : c.role = .client) :
    ∀ push, push ∈ pushHistoryList state ↔ PushStreamUsed state push :=
  (run_push_bound execution).history client

#print axioms PushBound.core
#print axioms PushBound.step
#print axioms run_push_bound
#print axioms run_push_history

end Http3Engine.Refinement

