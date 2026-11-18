import Http3EngineSpec.ReceiveWindowGoaway
import Http3EngineSpec.UnknownInput
import Http3EngineSpec.PushDeclarationsRun

namespace Http3Engine.Refinement

theorem ReceiveWindow.core {c : Config} {before after : Connection} {event : Event}
    (valid : ReceiveWindow c before) (context : PushContext c before) (encoding : EncodingState before)
    (transition : CoreStep c before event after) : ReceiveWindow c after := by
  cases transition with
  | startup => exact valid.requestStartup.flushFeedback
  | openQpack => exact valid
  | allocate direction _ => exact valid.allocate direction
  | abandonAllocation direction id _ => exact valid.abandonAllocation direction id
  | retireStream id _ => exact valid.retireStream id
  | retirePush push _ => exact valid.retirePush push
  | allocated request id _ _ _ _ _ _ => exact valid.allocationComplete request id
  | allocationFailed request reason _ _ _ _ => exact valid.allocationFailed request reason
  | opened request kind id _ _ _ _ _ => exact (valid.startup kind id).flushFeedback
  | openFailed request reason _ _ _ => exact valid.startupFailed reason
  | peerOpen id _ fresh => exact valid.peerOpen context id fresh
  | «prefix» id kind stop _ _ => exact valid.peerPrefix id kind stop
  | pushId id push _ _ => exact valid.peerPushId context id push
  | frame id raw limits row duplicates excess repair _ _ _ _ _ _ =>
      exact valid.receiveFrame context id (decodedPeerFrame limits c before row raw) duplicates excess repair
  | sectionPrefix id push pfx _ _ => exact valid.receiveSectionPrefix id push pfx
  | sectionRequired id push encoded _ _ _ => exact valid.receiveSectionRequired id push encoded
  | sectionComplete id head limits bytes duplicates excess repair _ _ _ =>
      exact valid.receiveSectionComplete context id (completedPeerSection head limits bytes) duplicates excess repair
  | sectionTooLarge id _ _ _ _ _ _ => exact valid.receiveSectionTooLarge context id
  | dataChunk id bytes _ _ _ => exact valid.receiveFrame context id (.data bytes) false false false
  | encoder id instruction _ => exact valid.receiveEncoder id instruction
  | decoder id instruction _ => exact valid.receiveDecoder id instruction
  | malformed id fault _ escalate => exact valid.faultResult context id fault escalate
  | finish id _ => exact valid.receiveFinish context id
  | reset id error _ _ => exact valid.receiveReset context id error
  | stop id error _ _ => exact valid.receiveStop context id error
  | ignored => exact receiveUnknown_preserves _ _ _ valid valid
  | resume id duplicates excess repair => exact valid.resume context id duplicates excess repair
  | request id target fields sec _ allowed => exact valid.sendRequest id target fields sec allowed.1
  | headers _ _ _ _ _ accepted => exact valid.sendHeaders accepted
  | data _ _ _ accepted => exact valid.sendData accepted
  | finishSending _ _ _ accepted => exact valid.finishSending accepted
  | promise parent push fields sec _ allowed => exact valid.sendPromise parent push fields sec allowed.1
  | openPush id push allowed => exact valid.openPush id push allowed.1
  | increasePush => exact valid
  | cancelPush push _ => exact valid.cancelPush context push
  | cancelReceivedPush push _ => exact valid.rejectPush context push
  | cancelRequest id error _ => exact valid.cancelStream context id error _
  | stopReading _ _ accepted => exact valid.stopReading accepted
  | goaway bound allowed => exact valid.sendGoaway context encoding bound allowed
  | encode => exact valid
  | feedbackOne _ _ accepted => exact valid.feedbackOne _ accepted
  | unknownFrame => exact valid
  | unknownStream id kind bytes error _ => exact valid.openUnknown id kind bytes error
  | tick | activity => exact valid
  | earlyOutcome _ accepted _ _ => exact valid.earlyOutcome accepted
  | earlyRestarted _ epoch _ _ _ _ => exact ReceiveWindow.earlyRestarted c _ epoch
  | expirePush push previous found _ _ _ =>
      split
      · exact valid
      · rename_i id linked
        have outside := valid.putPushOutside context push { previous with cancelled := true } found linked
        have updated := context.putPushSame push previous { previous with cancelled := true } found rfl rfl
        exact outside.cancelStream updated .requestCancelled
  | excessive | keepalive | idleClose | gracefulClose | abortConnection | transportClosed => exact valid
  | tunnelFailure id _ => exact valid.cancelStream context id .connect
  | originInvalid =>
      apply ReceiveWindow.emit
      apply ReceiveWindow.foldContext (state := { before with originUsable := false }) valid context
      · intro next push holds links
        exact holds.rejectPush links push
      · intro next push links
        exact links.rejectPush push
  | fallback | drain => exact valid

theorem ReceiveWindow.completeResponse {c : Config} {state next : Connection}
    (valid : ReceiveWindow c state) {id : Nat} {fields : List FieldLine} {sec : Section} {body : Bytes}
    (accepted : Http3Engine.completeResponse c state id fields sec body = some next) :
    ReceiveWindow c next := by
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

theorem ReceiveWindow.result {c : Config} {before after : Connection} {event : Event}
    (valid : ReceiveWindow c before) (context : PushContext c before) (encoding : EncodingState before)
    (transition : Result c before event after) : ReceiveWindow c after := by
  cases transition with
  | core _ step => exact valid.core context encoding step
  | escalate => exact valid
  | errorResponse next id row status fields sec clean core _ _ _ _ _ _ _ _ _ _ _ =>
      have nextValid := valid.core context encoding core
      apply ReceiveWindow.afterSendSection
      exact nextValid
  | finalInsteadOfContinue next base response id fields sec body core continued baseState accepted =>
      have nextValid := valid.core context encoding core
      subst base
      exact ReceiveWindow.completeResponse (state := { next with lower := before.lower }) nextValid accepted
  | otherOversizedStatus next id row status fields sec added core _ _ _ _ _ _ _ _ =>
      have nextValid := valid.core context encoding core
      apply ReceiveWindow.afterSendSection
      exact nextValid
  | cancelAfterReset id row error input _ _ _ _ _ _ =>
      exact (valid.receiveReset context id error).cancelStream (context.receiveReset id error) id _ _

theorem ReceiveWindow.step {c : Config} {before after : Connection} {event : Event}
    (valid : ReceiveWindow c before) (context : PushContext c before) (encoding : EncodingState before)
    (transition : Step c before event after) : ReceiveWindow c after := by
  rcases transition with ⟨_, _, intermediate, chosen, result, choices, rfl⟩ |
    ⟨lower, upper, _, _, _, _, rfl⟩
  · have chosenValid : ReceiveWindow c chosen := by
      have intermediateValid := valid.result context encoding result
      rcases choices with rfl | ⟨_, _, _, _, _, rfl⟩ <;> exact intermediateValid
    unfold Http3Engine.closeNotifications
    split
    · apply chosenValid.fold
      intro next id good
      split <;> exact good
    · exact chosenValid
  · exact valid

theorem ReceiveWindow.run {c : Config} (configuration : ConfigValid c)
    {before after : Connection} {events : List Event}
    (valid : ReceiveWindow c before) (context : PushContext c before) (encoding : EncodingState before)
    (execution : Run c before events after) : ReceiveWindow c after := by
  induction execution with
  | nil => exact valid
  | cons before next final event rest transition tail ih =>
    exact ih (valid.step context encoding transition) (context.step transition) (encoding.step configuration transition)

theorem run_receive_window {c : Config} (configuration : ConfigValid c) {negotiated : Negotiated}
    {events : List Event} {state : Connection} (execution : Run c (initial c negotiated) events state) :
    ReceiveWindow c state :=
  (initial_receive_window c negotiated).run configuration
    (initial_push_context c negotiated) (initial_encoding_state c negotiated) execution

theorem BelowGoaway.not_covered {goaway : Option Nat} {id : Nat} (below : BelowGoaway goaway id) :
    Http3Spec.goawayCovers goaway id = false := by
  cases goaway with
  | none => rfl
  | some bound =>
    have within := below bound rfl
    simp [Http3Spec.goawayCovers]
    omega

theorem run_request_goaway {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state) (server : c.role = .server)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (kind : row.kind = .request) (opened : row.receivingOpen = true) :
    Http3Spec.goawayCovers state.sentGoaway id = false :=
  (((run_receive_window configuration execution) id row found opened).1 server kind).not_covered

theorem run_push_goaway {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    {id push : Nat} {row : Stream} (found : state.streams id = some row)
    (kind : row.kind = .push push) (opened : row.receivingOpen = true) :
    Http3Spec.goawayCovers state.sentGoaway push = false := by
  have client := run_receiving_push_client execution found kind opened
  exact ((((run_receive_window configuration execution) id row found opened).2 client push kind).1).not_covered

theorem run_push_waits_for_promise {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    {id push : Nat} {row : Stream} (found : state.streams id = some row)
    (kind : row.kind = .push push) (opened : row.receivingOpen = true) (waiting : ¬ PushReady state row) :
    ∃ promise, state.pushes push = some promise ∧ promise.stream = some id ∧ promise.fields = none := by
  have client := run_receiving_push_client execution found kind opened
  obtain ⟨promise, present, linked, prepared⟩ := run_push_preparation execution client found kind
  have active := (((run_receive_window configuration execution) id row found opened).2 client push kind).2 promise present
  refine ⟨promise, present, linked, ?_⟩
  by_contra known
  have usable : promise.usable = true := by
    have cancelled := (run_push_declarations execution client push promise present known).2.1
    cases choice : promise.usable
    · have impossible := cancelled choice
      simp [active] at impossible
    · rfl
  apply waiting
  intro other same
  have equal : other = push := by simpa [kind] using same.symm
  subst other
  exact ⟨promise, present, known, usable, active⟩

#print axioms ReceiveWindow.core
#print axioms ReceiveWindow.step
#print axioms run_receive_window
#print axioms run_request_goaway
#print axioms run_push_goaway
#print axioms run_push_waits_for_promise

end Http3Engine.Refinement
