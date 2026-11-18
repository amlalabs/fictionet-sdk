import Http3EngineSpec.CriticalRoutingInput
import Http3EngineSpec.UnknownInput
import Http3EngineSpec.CriticalRoutingSending

namespace Http3Engine.Refinement

theorem CriticalRouting.core {c : Config} {before after : Connection} {event : Event}
    (valid : CriticalRouting before) (transition : CoreStep c before event after) :
    CriticalRouting after := by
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
  | earlyRestarted _ epoch _ _ _ _ => exact CriticalRouting.earlyRestarted c _ epoch
  | expirePush push row _ _ _ _ =>
      split
      · exact valid
      · exact (valid.putPush push { row with cancelled := true }).cancelStream c _ .requestCancelled
  | excessive | keepalive | idleClose | gracefulClose | abortConnection => exact valid
  | transportClosed cause _ => exact valid.providerClosed c cause
  | tunnelFailure id _ => exact valid.cancelStream c id .connect
  | originInvalid =>
      apply CriticalRouting.emit
      apply CriticalRouting.fold (state := { before with originUsable := false }) valid
      intro next push holds
      exact holds.rejectPush c push
  | fallback | drain => exact valid

theorem CriticalRouting.completeResponse {state next : Connection} (valid : CriticalRouting state)
    {c : Config} {id : Nat} {fields : List FieldLine} {sec : Section} {body : Bytes}
    (accepted : Http3Engine.completeResponse c state id fields sec body = some next) :
    CriticalRouting next := by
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

theorem CriticalRouting.result {c : Config} {before after : Connection} {event : Event}
    (valid : CriticalRouting before) (transition : Result c before event after) :
    CriticalRouting after := by
  cases transition with
  | core _ step => exact valid.core step
  | escalate => exact valid
  | errorResponse next id row status fields sec clean core _ _ _ _ _ _ _ _ _ _ _ =>
      have nextValid := valid.core core
      apply CriticalRouting.afterSendSection
      exact nextValid
  | finalInsteadOfContinue next base response id fields sec body core continued baseState accepted =>
      have nextValid := valid.core core
      subst base
      exact CriticalRouting.completeResponse (state := { next with lower := before.lower }) nextValid accepted
  | otherOversizedStatus next id row status fields sec added core _ _ _ _ _ _ _ _ =>
      have nextValid := valid.core core
      apply CriticalRouting.afterSendSection
      exact nextValid
  | cancelAfterReset id row error input _ _ _ _ _ _ =>
      exact (valid.receiveReset c id error).cancelStream c id _ _

theorem CriticalRouting.wireChoices {before result chosen : Connection}
    (valid : CriticalRouting result) (choices : WireChoices before result chosen) :
    CriticalRouting chosen := by
  rcases choices with rfl | ⟨_, _, _, _, _, rfl⟩ <;> exact valid

theorem CriticalRouting.closeNotifications {after : Connection} (valid : CriticalRouting after)
    (c : Config) (before : Connection) : CriticalRouting (Http3Engine.closeNotifications c before after) := by
  classical
  unfold Http3Engine.closeNotifications
  split
  · apply valid.fold
    intro next id good
    split <;> exact good
  · exact valid

theorem CriticalRouting.step {c : Config} {before after : Connection} {event : Event}
    (valid : CriticalRouting before) (transition : Step c before event after) : CriticalRouting after := by
  rcases transition with ⟨_, _, intermediate, chosen, result, choices, rfl⟩ |
    ⟨lower, upper, _, _, _, _, rfl⟩
  · exact ((valid.result result).wireChoices choices).closeNotifications c before
  · exact valid

theorem CriticalRouting.run {c : Config} {before after : Connection} {events : List Event}
    (valid : CriticalRouting before) (execution : Run c before events after) : CriticalRouting after := by
  induction execution with
  | nil => exact valid
  | cons before next final event rest transition tail ih => exact ih (valid.step transition)

/-- Critical routing follows from initialization and every real transition;
semantic parser-source admission need not assume a matching pointer. -/
theorem run_critical_routing {c : Config} {negotiated : Negotiated}
    {events : List Event} {after : Connection}
    (execution : Run c (initial c negotiated) events after) : CriticalRouting after :=
  (initial_critical_routing c negotiated).run execution

theorem run_encoder_routed {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} (execution : Run c (initial c negotiated) events state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (open_ : row.receivingOpen = true) (kind : row.kind = .encoder) :
    state.peerEncoder = some id :=
  (run_critical_routing execution id row found open_).1 kind

theorem run_decoder_routed {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} (execution : Run c (initial c negotiated) events state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (open_ : row.receivingOpen = true) (kind : row.kind = .decoder) :
    state.peerDecoder = some id :=
  (run_critical_routing execution id row found open_).2.1 kind

theorem run_control_routed {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} (execution : Run c (initial c negotiated) events state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (open_ : row.receivingOpen = true) (kind : row.kind = .control) :
    state.peerControl = some id :=
  (run_critical_routing execution id row found open_).2.2 kind

#print axioms CriticalRouting.core
#print axioms CriticalRouting.step
#print axioms run_critical_routing
#print axioms run_encoder_routed
#print axioms run_decoder_routed
#print axioms run_control_routed

end Http3Engine.Refinement
