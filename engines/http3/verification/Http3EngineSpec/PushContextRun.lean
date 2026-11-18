import Http3EngineSpec.PushContextSending
import Http3EngineSpec.UnknownInput

namespace Http3Engine.Refinement

theorem PushContext.core {c : Config} {before after : Connection} {event : Event}
    (valid : PushContext c before) (transition : CoreStep c before event after) : PushContext c after := by
  cases transition with
  | startup => exact valid.requestStartup.flushFeedback
  | openQpack kind _ => exact valid
  | allocate direction _ => exact valid.allocate direction
  | abandonAllocation direction id _ => exact valid.abandonAllocation direction id
  | retireStream id _ => exact valid.retireStream id
  | retirePush push ready => exact valid.retirePush push ready
  | allocated request id _ _ _ _ _ _ => exact valid.allocationComplete request id
  | allocationFailed request reason _ _ _ _ => exact valid.allocationFailed request reason
  | opened request kind id _ _ _ _ fresh => exact (valid.startup kind id fresh).flushFeedback
  | openFailed request reason _ _ _ => exact valid.startupFailed reason
  | peerOpen id provider fresh => exact valid.peerOpen id provider fresh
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
  | ignored => exact receiveUnknown_preserves _ _ _ valid valid
  | resume id duplicates excess repair => exact valid.resume id duplicates excess repair
  | request id target fields sec _ allowed =>
      exact valid.sendRequest id target fields sec allowed.2.2.2.2.2.1
  | headers _ _ _ _ _ allowed => exact valid.sendHeaders allowed
  | data _ _ _ allowed => exact valid.sendData allowed
  | finishSending _ _ _ allowed => exact valid.finishSending allowed
  | promise parent push fields sec _ allowed => exact valid.sendPromise parent push fields sec allowed.1
  | openPush id push allowed => exact valid.openPush id push allowed.1
  | increasePush push _ => exact valid.increasePush push
  | cancelPush push _ => exact valid.cancelPush push
  | cancelReceivedPush push _ => exact valid.rejectPush push
  | cancelRequest id error _ => exact valid.cancelStream id error _
  | stopReading _ _ allowed => exact valid.stopReading allowed
  | goaway bound _ => exact valid.sendGoaway bound
  | encode instruction _ table _ => exact valid
  | feedbackOne _ _ allowed => exact valid.feedbackOne _ allowed
  | unknownFrame => exact valid
  | unknownStream id kind bytes error allowed => exact valid.openUnknown id kind bytes error allowed.2.2.2.1
  | tick | activity => exact valid
  | earlyOutcome _ accepted _ _ => exact valid.earlyOutcome accepted
  | earlyRestarted _ epoch _ _ _ _ => exact PushContext.earlyRestarted c _ epoch
  | expirePush push row found _ _ _ =>
      split
      · exact valid
      · exact (valid.putPushSame push row { row with cancelled := true } found rfl rfl).cancelStream _ .requestCancelled
  | excessive | keepalive | idleClose | gracefulClose | abortConnection => exact valid
  | transportClosed cause _ => exact valid
  | tunnelFailure id _ => exact valid.cancelStream id .connect
  | originInvalid =>
      apply PushContext.emit
      apply PushContext.fold (state := { before with originUsable := false }) valid
      intro next push holds
      exact holds.rejectPush push
  | fallback | drain => exact valid

theorem PushContext.completeResponse {c : Config} {state next : Connection} (valid : PushContext c state)
    {id : Nat} {fields : List FieldLine} {sec : Section} {body : Bytes}
    (accepted : Http3Engine.completeResponse c state id fields sec body = some next) :
    PushContext c next := by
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

theorem PushContext.result {c : Config} {before after : Connection} {event : Event}
    (valid : PushContext c before) (transition : Result c before event after) : PushContext c after := by
  cases transition with
  | core _ step => exact valid.core step
  | escalate => exact valid
  | errorResponse next id row status fields sec clean core _ _ _ _ _ _ _ _ _ _ _ =>
      have nextValid := valid.core core
      apply PushContext.afterSendSection
      exact nextValid
  | finalInsteadOfContinue next base response id fields sec body core continued baseState accepted =>
      have nextValid := valid.core core
      subst base
      exact PushContext.completeResponse (state := { next with lower := before.lower }) nextValid accepted
  | otherOversizedStatus next id row status fields sec added core _ _ _ _ _ _ _ _ =>
      have nextValid := valid.core core
      apply PushContext.afterSendSection
      exact nextValid
  | cancelAfterReset id row error input _ _ _ _ _ _ =>
      exact (valid.receiveReset id error).cancelStream id _ _

theorem PushContext.wireChoices {c : Config} {before result chosen : Connection}
    (valid : PushContext c result) (choices : WireChoices before result chosen) : PushContext c chosen := by
  rcases choices with rfl | ⟨_, _, _, _, _, rfl⟩ <;> exact valid

theorem PushContext.closeNotifications {c : Config} {after : Connection} (valid : PushContext c after)
    (before : Connection) : PushContext c (Http3Engine.closeNotifications c before after) := by
  classical
  unfold Http3Engine.closeNotifications
  split
  · apply valid.fold
    intro next id good
    split <;> exact good
  · exact valid

theorem PushContext.step {c : Config} {before after : Connection} {event : Event}
    (valid : PushContext c before) (transition : Step c before event after) : PushContext c after := by
  rcases transition with ⟨_, _, intermediate, chosen, result, choices, rfl⟩ |
    ⟨lower, upper, _, _, _, _, rfl⟩
  · exact ((valid.result result).wireChoices choices).closeNotifications before
  · exact valid

theorem PushContext.run {c : Config} {before after : Connection} {events : List Event}
    (valid : PushContext c before) (execution : Run c before events after) : PushContext c after := by
  induction execution with
  | nil => exact valid
  | cons before next final event rest transition tail ih => exact ih (valid.step transition)

theorem run_push_context {c : Config} {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state) : PushContext c state :=
  (initial_push_context c negotiated).run execution

theorem run_receiving_push_client {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} (execution : Run c (initial c negotiated) events state)
    {id push : Nat} {row : Stream} (found : state.streams id = some row)
    (kind : row.kind = .push push) (opened : row.receivingOpen = true) : c.role = .client :=
  ((run_push_context execution).row found).1 push kind opened

theorem run_push_preparation {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} (execution : Run c (initial c negotiated) events state)
    (client : c.role = .client) {id push : Nat} {row : Stream}
    (found : state.streams id = some row) (kind : row.kind = .push push) :
    ∃ promise, state.pushes push = some promise ∧ promise.stream = some id ∧
      row.requestFields = preparedPromise promise :=
  ((run_push_context execution).row found).2.1 client push kind

#print axioms PushContext.core
#print axioms PushContext.step
#print axioms run_push_context
#print axioms run_receiving_push_client
#print axioms run_push_preparation

end Http3Engine.Refinement
