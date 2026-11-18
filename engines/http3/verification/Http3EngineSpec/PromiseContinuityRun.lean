import Http3EngineSpec.PromiseContinuityPeers
import Http3EngineSpec.UnknownInput
import Http3EngineSpec.PromiseContinuitySending

namespace Http3Engine.Refinement

theorem PromiseContinuity.core {c : Config} {before after : Connection} {event : Event}
    (client : c.role = .client) (direction : PushDirection c before) (bounded : PushBound c before)
    (transition : CoreStep c before event after) : PromiseContinuity before after := by
  cases transition with
  | startup => exact (PromiseContinuity.requestStartup before).trans (PromiseContinuity.flushFeedback _)
  | openQpack kind _ => exact .keep rfl rfl rfl rfl
  | allocate direction _ => exact .allocate before direction
  | abandonAllocation direction id _ => exact .abandonAllocation before direction id
  | retireStream id _ => exact .retireStream before id
  | retirePush push allowed => exact .retirePush bounded client push allowed
  | allocated request id _ _ _ _ _ _ => exact .allocationComplete before request id
  | allocationFailed request reason _ _ _ _ => exact .allocationFailed before request reason
  | opened request kind id _ _ _ _ _ =>
      exact (PromiseContinuity.startup c before kind id).trans (PromiseContinuity.flushFeedback _)
  | openFailed request reason _ _ _ => exact .startupFailed before reason
  | peerOpen id _ _ => exact .peerOpen c before id
  | «prefix» id kind stop _ _ => exact .peerPrefix c before id kind stop
  | pushId id push _ _ => exact .peerPushId c before id push
  | frame id raw limits row duplicates excess repair _ _ _ _ _ _ =>
      exact .receiveFrame c before id (decodedPeerFrame limits c before row raw) duplicates excess repair
  | sectionPrefix id push pfx _ _ => exact .receiveSectionPrefix c before id push pfx
  | sectionRequired id push encoded _ _ _ => exact .receiveSectionRequired c before id push encoded
  | sectionComplete id head limits bytes duplicates excess repair _ _ _ =>
      exact .receiveSectionComplete c before id (completedPeerSection head limits bytes) duplicates excess repair
  | sectionTooLarge id _ _ _ _ _ _ => exact .receiveSectionTooLarge c before id
  | dataChunk id bytes _ _ _ => exact .receiveFrame c before id (.data bytes) false false false
  | encoder id instruction _ => exact .receiveEncoder c before id instruction
  | decoder id instruction _ => exact .receiveDecoder before id instruction
  | malformed id fault _ escalate => exact .faultResult c before id fault escalate
  | finish id _ => exact .receiveFinish c before id
  | reset id error _ _ => exact .receiveReset c before id error
  | stop id error _ _ => exact .receiveStop c before id error
  | ignored => exact receiveUnknown_preserves (P := PromiseContinuity before) _ _ _ (.keep rfl rfl rfl rfl) (.keep rfl rfl rfl rfl)
  | resume id duplicates excess repair => exact .resume c before id duplicates excess repair
  | request id target fields sec _ _ => exact .sendRequest c before id target fields sec
  | headers _ _ _ _ _ allowed => exact .sendHeaders c allowed
  | data _ _ _ allowed => exact .sendData c allowed
  | finishSending _ _ _ allowed => exact .finishSending c client direction allowed
  | promise parent push fields sec _ allowed =>
      have server := allowed.1
      rw [client] at server
      cases server
  | openPush id push allowed =>
      have server := allowed.1
      rw [client] at server
      cases server
  | increasePush push allowed => exact .increasePush before push allowed.2.2.2.2
  | cancelPush push _ => exact .cancelPush c before push
  | cancelReceivedPush push _ => exact .rejectPush c before push
  | cancelRequest id error _ => exact .cancelStream c before id error _
  | stopReading _ _ allowed => exact .stopReading c allowed
  | goaway bound _ => exact .sendGoaway c before bound
  | encode instruction _ table _ => exact .keep rfl rfl rfl rfl
  | feedbackOne _ _ allowed => exact .feedbackOne _ allowed
  | unknownFrame => exact .keep rfl rfl rfl rfl
  | unknownStream id kind bytes error _ => exact .openUnknown before id kind bytes error
  | tick | activity => exact .keep rfl rfl rfl rfl
  | earlyOutcome _ accepted _ _ => exact .earlyOutcome c before accepted
  | earlyRestarted old epoch current _ fresh _ =>
      exact .earlyRestarted c before epoch (by omega)
  | expirePush push row found _ _ _ =>
      split
      · exact .keep rfl rfl rfl rfl
      · exact (PromiseContinuity.putPush before push { row with cancelled := true }
          (by simp [found]) (by simp [found]) (by simp [found])).trans (PromiseContinuity.cancelStream c _ _ .requestCancelled)
  | excessive | keepalive | idleClose | gracefulClose | abortConnection => exact .keep rfl rfl rfl rfl
  | transportClosed cause _ => exact .keep rfl rfl rfl rfl
  | tunnelFailure id _ => exact .cancelStream c before id .connect
  | originInvalid =>
      apply PromiseContinuity.trans ?_ (PromiseContinuity.emit _ _ _)
      apply PromiseContinuity.trans (middle := { before with originUsable := false })
        (PromiseContinuity.keep (before := before) rfl rfl rfl rfl)
      exact PromiseContinuity.fold _ _ _ (fun next push => PromiseContinuity.rejectPush c next push)
  | fallback | drain => exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.completeResponse {c : Config} {state next : Connection}
    (client : c.role = .client) (direction : PushDirection c state)
    {id : Nat} {fields : List FieldLine} {sec : Section} {body : Bytes}
    (accepted : Http3Engine.completeResponse c state id fields sec body = some next) :
    PromiseContinuity state next := by
  unfold Http3Engine.completeResponse at accepted
  cases headers : Http3Engine.sendHeaders c state id fields sec true with
  | none => simp [headers] at accepted
  | some headerState =>
    have headerValid := PromiseContinuity.sendHeaders c headers
    have headerDirection := direction.sendHeaders headers
    simp only [headers, Option.bind_eq_bind, Option.bind_some] at accepted
    cases found : headerState.streams id with
    | none => simp [found] at accepted
    | some row =>
      simp only [found, Option.bind_some] at accepted
      split at accepted
      · cases accepted
      · split at accepted
        · exact headerValid.trans (PromiseContinuity.finishSending c client headerDirection accepted)
        · cases data : Http3Engine.sendData c headerState id body with
          | none => simp [data] at accepted
          | some sent =>
            exact (headerValid.trans (PromiseContinuity.sendData c data)).trans
              (PromiseContinuity.finishSending c client (headerDirection.sendData data)
                (by simpa only [data, Option.bind_some] using accepted))

theorem PromiseContinuity.result {c : Config} {before after : Connection} {event : Event}
    (client : c.role = .client) (direction : PushDirection c before) (bounded : PushBound c before)
    (transition : Result c before event after) : PromiseContinuity before after := by
  cases transition with
  | core _ step => exact .core client direction bounded step
  | escalate => exact .keep rfl rfl rfl rfl
  | errorResponse next id row status fields sec clean core _ _ _ _ _ _ _ _ _ _ _ =>
      have server : c.role = .server := by assumption
      rw [client] at server
      cases server
  | finalInsteadOfContinue next base response id fields sec body core continued baseState accepted =>
      have nextValid := PromiseContinuity.core client direction bounded core
      have nextDirection := direction.core core
      subst base
      apply nextValid.trans
      apply PromiseContinuity.trans ?_
        (PromiseContinuity.completeResponse (state := { next with lower := before.lower }) client nextDirection accepted)
      exact .keep rfl rfl rfl rfl
  | otherOversizedStatus next id row status fields sec added core _ _ _ _ _ _ _ _ =>
      have nextValid := PromiseContinuity.core client direction bounded core
      apply nextValid.trans
      apply PromiseContinuity.trans ?_ (PromiseContinuity.afterSendSection c _ _ _)
      exact .keep rfl rfl rfl rfl
  | cancelAfterReset id row error input _ _ _ _ _ _ =>
      exact (PromiseContinuity.receiveReset c before id error).trans (PromiseContinuity.cancelStream c _ id _ _)

theorem PromiseContinuity.wireChoices {before result chosen : Connection}
    (choices : WireChoices before result chosen) : PromiseContinuity result chosen := by
  rcases choices with rfl | ⟨_, _, _, _, _, rfl⟩ <;> exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.closeNotifications (c : Config) (before after : Connection) :
    PromiseContinuity after (Http3Engine.closeNotifications c before after) := by
  classical
  unfold Http3Engine.closeNotifications
  split
  · apply PromiseContinuity.fold
    intro next id
    split <;> exact .keep rfl rfl rfl rfl
  · exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.step {c : Config} {before after : Connection} {event : Event}
    (client : c.role = .client) (direction : PushDirection c before) (bounded : PushBound c before)
    (transition : Step c before event after) : PromiseContinuity before after := by
  rcases transition with ⟨_, _, intermediate, chosen, result, choices, rfl⟩ |
    ⟨lower, upper, _, _, _, _, rfl⟩
  · exact ((PromiseContinuity.result client direction bounded result).trans
      (PromiseContinuity.wireChoices choices)).trans (PromiseContinuity.closeNotifications c before _)
  · exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.run {c : Config} {before after : Connection} {events : List Event}
    (client : c.role = .client) (direction : PushDirection c before) (bounded : PushBound c before)
    (execution : Run c before events after) : PromiseContinuity before after := by
  induction execution with
  | nil => exact .refl _
  | cons before next final event rest transition tail ih =>
    exact (PromiseContinuity.step client direction bounded transition).trans
      (ih (direction.step transition) (bounded.step transition))

theorem run_linked_permission {c : Config} {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state) (client : c.role = .client) :
    LinkedPermission state :=
  (PromiseContinuity.run client (initial_push_direction c negotiated)
    (initial_push_bound c negotiated) execution).permissions (initial_linked_permission c negotiated)

#print axioms PromiseContinuity.core
#print axioms PromiseContinuity.result
#print axioms PromiseContinuity.step
#print axioms PromiseContinuity.run
#print axioms run_linked_permission

end Http3Engine.Refinement
