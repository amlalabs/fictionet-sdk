import Http3EngineSpec.PushDeclarationsSending
import Http3EngineSpec.UnknownInput

namespace Http3Engine.Refinement

theorem PushDeclarations.core {c : Config} {before after : Connection} {event : Event}
    (valid : PushDeclarations c before) (transition : CoreStep c before event after) :
    PushDeclarations c after := by
  cases transition with
  | startup => exact valid.requestStartup.flushFeedback
  | openQpack => exact valid
  | allocate direction _ => exact valid.allocate direction
  | abandonAllocation direction id _ => exact valid.abandonAllocation direction id
  | retireStream => exact valid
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
  | ignored => exact receiveUnknown_preserves _ _ _ valid valid
  | resume id duplicates excess repair => exact valid.resume id duplicates excess repair
  | request id target fields sec _ _ => exact valid.sendRequest id target fields sec
  | headers _ _ _ _ _ accepted => exact valid.sendHeaders accepted
  | data _ _ _ accepted => exact valid.sendData accepted
  | finishSending _ _ _ accepted => exact valid.finishSending accepted
  | promise parent push fields sec _ allowed => exact PushDeclarations.sendPromise parent push fields sec allowed.1
  | openPush id push allowed => exact PushDeclarations.openPush id push allowed.1
  | increasePush push _ => exact valid.increasePush push
  | cancelPush push _ => exact valid.cancelPush push
  | cancelReceivedPush push _ => exact valid.rejectPush push
  | cancelRequest id error _ => exact valid.cancelStream id error _
  | stopReading _ _ accepted => exact valid.stopReading accepted
  | goaway bound _ => exact valid.sendGoaway bound
  | encode => exact valid
  | feedbackOne _ _ accepted => exact valid.feedbackOne _ accepted
  | unknownFrame | unknownStream | tick | activity => exact valid
  | earlyOutcome _ accepted _ _ => exact valid.earlyOutcome accepted
  | earlyRestarted _ epoch _ _ _ _ => exact PushDeclarations.earlyRestarted c _ epoch
  | expirePush push previous found _ _ _ =>
      split
      · exact valid
      · apply PushDeclarations.cancelStream
        exact valid.putPushSame push { previous with cancelled := true }
          (by simp [found]) (by simp [found]) (by simp [found]) (by simp)
  | excessive | keepalive | idleClose | gracefulClose | abortConnection | transportClosed => exact valid
  | tunnelFailure id _ => exact valid.cancelStream id .connect
  | originInvalid =>
      apply PushDeclarations.emit
      apply PushDeclarations.fold (state := { before with originUsable := false }) valid
      intro next push holds
      exact holds.rejectPush push
  | fallback | drain => exact valid

theorem PushDeclarations.completeResponse {c : Config} {state next : Connection}
    (valid : PushDeclarations c state) {id : Nat} {fields : List FieldLine} {sec : Section} {body : Bytes}
    (accepted : Http3Engine.completeResponse c state id fields sec body = some next) :
    PushDeclarations c next := by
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

theorem PushDeclarations.result {c : Config} {before after : Connection} {event : Event}
    (valid : PushDeclarations c before) (transition : Result c before event after) :
    PushDeclarations c after := by
  cases transition with
  | core _ step => exact valid.core step
  | escalate => exact valid
  | errorResponse next id row status fields sec clean core _ _ _ _ _ _ _ _ _ _ _ =>
      have nextValid := valid.core core
      apply PushDeclarations.afterSendSection
      exact nextValid
  | finalInsteadOfContinue next base response id fields sec body core continued baseState accepted =>
      have nextValid := valid.core core
      subst base
      exact PushDeclarations.completeResponse (state := { next with lower := before.lower }) nextValid accepted
  | otherOversizedStatus next id row status fields sec added core _ _ _ _ _ _ _ _ =>
      have nextValid := valid.core core
      apply PushDeclarations.afterSendSection
      exact nextValid
  | cancelAfterReset id row error input _ _ _ _ _ _ =>
      exact (valid.receiveReset id error).cancelStream id _ _

theorem PushDeclarations.step {c : Config} {before after : Connection} {event : Event}
    (valid : PushDeclarations c before) (transition : Step c before event after) :
    PushDeclarations c after := by
  rcases transition with ⟨_, _, intermediate, chosen, result, choices, rfl⟩ |
    ⟨lower, upper, _, _, _, _, rfl⟩
  · have chosenValid : PushDeclarations c chosen := by
      have intermediateValid := valid.result result
      rcases choices with rfl | ⟨_, _, _, _, _, rfl⟩ <;> exact intermediateValid
    unfold Http3Engine.closeNotifications
    split
    · apply chosenValid.fold
      intro next id good
      split <;> exact good
    · exact chosenValid
  · exact valid

theorem PushDeclarations.run {c : Config} {before after : Connection} {events : List Event}
    (valid : PushDeclarations c before) (execution : Run c before events after) :
    PushDeclarations c after := by
  induction execution with
  | nil => exact valid
  | cons before next final event rest transition tail ih => exact ih (valid.step transition)

theorem run_push_declarations {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} (execution : Run c (initial c negotiated) events state) :
    PushDeclarations c state := (initial_push_declarations c negotiated).run execution

theorem run_push_request_grammar {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} (execution : Run c (initial c negotiated) events state)
    (client : c.role = .client) {id push : Nat} {row : Stream}
    (found : state.streams id = some row) (kind : row.kind = .push push)
    (known : ∃ promise, state.pushes push = some promise ∧ promise.fields ≠ none) :
    ReceivingRequestFields row.requestFields c.http.mandatoryAuthority := by
  obtain ⟨promise, present, linked, prepared⟩ := run_push_preparation execution client found kind
  obtain ⟨other, otherFound, declared⟩ := known
  have same : other = promise := Option.some.inj (otherFound.symm.trans present)
  subst other
  rw [prepared]
  exact (run_push_declarations execution client push promise present declared).1

#print axioms PushDeclarations.core
#print axioms PushDeclarations.step
#print axioms run_push_declarations
#print axioms run_push_request_grammar

end Http3Engine.Refinement
