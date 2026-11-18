import Http3EngineSpec.CompletedClosedSending
import Http3EngineSpec.UnknownInput

namespace Http3Engine.Refinement

theorem CompletedClosed.core {c : Config} {before after : Connection} {event : Event}
    (valid : CompletedClosed c before) (client : c.role = .client)
    (context : PushContext c before) (direction : PushDirection c before)
    (transition : CoreStep c before event after) : CompletedClosed c after := by
  cases transition with
  | startup => exact valid.requestStartup.flushFeedback
  | openQpack kind _ => exact valid
  | allocate direction _ => exact valid.allocate direction
  | abandonAllocation direction id _ => exact valid.abandonAllocation direction id
  | retireStream id _ => exact valid.retireStream id
  | retirePush push _ => exact valid.retirePush push
  | allocated request id _ _ _ _ _ _ => exact valid.allocationComplete request id
  | allocationFailed request reason _ _ _ _ => exact valid.allocationFailed request reason
  | opened request kind id _ _ _ _ _ => exact (valid.startup kind id).flushFeedback
  | openFailed request reason _ _ _ => exact valid.startupFailed reason
  | peerOpen id _ fresh => exact valid.peerOpen id fresh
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
  | malformed id fault _ escalate =>
      unfold faultResult
      split
      · exact valid
      · exact valid.cancelStream id fault.error
  | finish id _ => exact valid.receiveFinish context id
  | reset id error _ _ => exact valid.receiveReset id error
  | stop id error _ _ => exact valid.receiveStop id error
  | ignored => exact receiveUnknown_preserves _ _ _ valid valid
  | resume id duplicates excess repair => exact valid.resume context id duplicates excess repair
  | request id target fields sec _ allowed =>
      exact valid.sendRequest context id target fields sec allowed.2.2.2.2.2.1
  | headers _ _ _ _ _ allowed => exact valid.sendHeaders allowed
  | data _ _ _ allowed => exact valid.sendData allowed
  | finishSending _ _ _ allowed => exact valid.finishSending client direction allowed
  | promise parent push fields sec _ allowed =>
      have server := allowed.1
      rw [client] at server
      cases server
  | openPush id push allowed =>
      have server := allowed.1
      rw [client] at server
      cases server
  | increasePush push _ => exact valid.increasePush push
  | cancelPush push _ => exact valid.cancelPush push
  | cancelReceivedPush push _ => exact valid.rejectPush push
  | cancelRequest id error _ => exact valid.cancelStream id error _
  | stopReading _ _ allowed => exact valid.stopReading allowed
  | goaway bound _ => exact valid.sendGoaway bound
  | encode instruction _ table _ => exact valid
  | feedbackOne _ _ allowed => exact valid.feedbackOne _ allowed
  | unknownFrame => exact valid
  | unknownStream id kind bytes error _ => exact valid.openUnknown id kind bytes error
  | tick | activity => exact valid
  | earlyOutcome _ accepted _ _ => exact valid.earlyOutcome accepted
  | earlyRestarted _ epoch _ _ _ _ => exact CompletedClosed.earlyRestarted c _ epoch
  | expirePush push row found _ _ _ =>
      split
      · exact valid
      · exact (valid.putDefault push { row with cancelled := true }
          (by simp [found]) (by simp [found])).cancelStream _ .requestCancelled
  | excessive | keepalive | idleClose | gracefulClose | abortConnection => exact valid
  | transportClosed cause _ => exact valid
  | tunnelFailure id _ => exact valid.cancelStream id .connect
  | originInvalid =>
      apply CompletedClosed.emit
      apply CompletedClosed.fold (state := { before with originUsable := false }) valid
      intro next push holds
      exact holds.rejectPush push
  | fallback | drain => exact valid

theorem CompletedClosed.completeResponse {c : Config} {state next : Connection}
    (valid : CompletedClosed c state) (client : c.role = .client) (direction : PushDirection c state)
    {id : Nat} {fields : List FieldLine} {sec : Section} {body : Bytes}
    (accepted : Http3Engine.completeResponse c state id fields sec body = some next) :
    CompletedClosed c next := by
  unfold Http3Engine.completeResponse at accepted
  cases headers : Http3Engine.sendHeaders c state id fields sec true with
  | none => simp [headers] at accepted
  | some headerState =>
    have headerValid := valid.sendHeaders headers
    have headerDirection := direction.sendHeaders headers
    simp only [headers, Option.bind_eq_bind, Option.bind_some] at accepted
    cases found : headerState.streams id with
    | none => simp [found] at accepted
    | some row =>
      simp only [found, Option.bind_some] at accepted
      split at accepted
      · cases accepted
      · split at accepted
        · exact headerValid.finishSending client headerDirection accepted
        · cases data : Http3Engine.sendData c headerState id body with
          | none => simp [data] at accepted
          | some sent =>
            exact (headerValid.sendData data).finishSending client (headerDirection.sendData data)
              (by simpa only [data, Option.bind_some] using accepted)

theorem CompletedClosed.result {c : Config} {before after : Connection} {event : Event}
    (valid : CompletedClosed c before) (client : c.role = .client)
    (context : PushContext c before) (direction : PushDirection c before)
    (transition : Result c before event after) : CompletedClosed c after := by
  cases transition with
  | core _ step => exact valid.core client context direction step
  | escalate => exact valid
  | errorResponse next id row status fields sec clean core _ _ _ _ _ _ _ _ _ _ _ =>
      have nextValid := valid.core client context direction core
      apply CompletedClosed.afterSendSection
      exact nextValid
  | finalInsteadOfContinue next base response id fields sec body core continued baseState accepted =>
      have nextValid := valid.core client context direction core
      have nextDirection := direction.core core
      subst base
      exact CompletedClosed.completeResponse (state := { next with lower := before.lower })
        nextValid client nextDirection accepted
  | otherOversizedStatus next id row status fields sec added core _ _ _ _ _ _ _ _ =>
      have nextValid := valid.core client context direction core
      apply CompletedClosed.afterSendSection
      exact nextValid
  | cancelAfterReset id row error input _ _ _ _ _ _ =>
      exact (valid.receiveReset id error).cancelStream id _ _

theorem CompletedClosed.wireChoices {c : Config} {before result chosen : Connection}
    (valid : CompletedClosed c result) (choices : WireChoices before result chosen) : CompletedClosed c chosen := by
  rcases choices with rfl | ⟨_, _, _, _, _, rfl⟩ <;> exact valid

theorem CompletedClosed.closeNotifications {c : Config} {after : Connection} (valid : CompletedClosed c after)
    (before : Connection) : CompletedClosed c (Http3Engine.closeNotifications c before after) := by
  classical
  unfold Http3Engine.closeNotifications
  split
  · apply valid.fold
    intro next id good
    split <;> exact good
  · exact valid

theorem CompletedClosed.step {c : Config} {before after : Connection} {event : Event}
    (valid : CompletedClosed c before) (client : c.role = .client)
    (context : PushContext c before) (direction : PushDirection c before)
    (transition : Step c before event after) : CompletedClosed c after := by
  rcases transition with ⟨_, _, intermediate, chosen, result, choices, rfl⟩ |
    ⟨lower, upper, _, _, _, _, rfl⟩
  · exact ((valid.result client context direction result).wireChoices choices).closeNotifications before
  · exact valid

theorem CompletedClosed.run {c : Config} {before after : Connection} {events : List Event}
    (valid : CompletedClosed c before) (client : c.role = .client)
    (context : PushContext c before) (direction : PushDirection c before)
    (execution : Run c before events after) : CompletedClosed c after := by
  induction execution with
  | nil => exact valid
  | cons before next final event rest transition tail ih =>
      exact ih (valid.step client context direction transition) (context.step transition) (direction.step transition)

theorem run_completed_closed {c : Config} {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state) : CompletedClosed c state := by
  intro client
  exact (initial_completed_closed c negotiated).run client
    (initial_push_context c negotiated) (initial_push_direction c negotiated) execution client

#print axioms CompletedClosed.core
#print axioms CompletedClosed.step
#print axioms run_completed_closed

end Http3Engine.Refinement
