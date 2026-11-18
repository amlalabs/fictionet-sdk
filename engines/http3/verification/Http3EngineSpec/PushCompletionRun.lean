import Http3EngineSpec.PushCompletionSending
import Http3EngineSpec.UnknownInput

namespace Http3Engine.Refinement

/-- A FIN that reaches the receiver's successful push completion branch.
Deferred FINs count when resumed, using the saved stream and readiness. -/
def PushFinishEvent (state : Connection) (event : Event) (push : Nat) : Prop :=
  match event with
  | .finish id => ImmediatePushFinish state id push
  | .resume id _ _ _ => ResumedPushFinish state id push
  | _ => False

/-- A completion in a real execution, with its original connection epoch.
This records the input and its stream state, not a delivered cache bit. -/
inductive CompletedDuring (c : Config) :
    Connection → List Event → Connection → Nat → Nat → Prop where
  | here {before next after : Connection} {event : Event} {rest : List Event} {push : Nat}
      (transition : Step c before event next) (tail : Run c next rest after)
      (finished : PushFinishEvent before event push) :
      CompletedDuring c before (event :: rest) after before.epoch push
  | later {before next after : Connection} {event : Event} {rest : List Event} {epoch push : Nat}
      (transition : Step c before event next)
      (completed : CompletedDuring c next rest after epoch push) :
      CompletedDuring c before (event :: rest) after epoch push

theorem DeliveredBy.core {known : Nat → Nat → Prop} {c : Config}
    {before after : Connection} {event : Event} (valid : DeliveredBy known before)
    (client : c.role = .client) (direction : PushDirection c before)
    (completed : ∀ push, PushFinishEvent before event push → known before.epoch push)
    (transition : CoreStep c before event after) : DeliveredBy known after := by
  cases transition with
  | startup => exact valid.requestStartup.flushFeedback
  | openQpack kind _ => exact valid
  | allocate direction _ => exact valid.allocate direction
  | abandonAllocation direction id _ => exact valid.abandonAllocation direction id
  | retireStream id _ => exact valid.retireStream id
  | retirePush push allowed => exact valid.retirePush c client push allowed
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
  | finish id _ => exact valid.receiveFinish c id completed
  | reset id error _ _ => exact valid.receiveReset c id error
  | stop id error _ _ => exact valid.receiveStop c id error
  | ignored => exact receiveUnknown_preserves _ _ _ valid valid
  | resume id duplicates excess repair => exact valid.resume c id duplicates excess repair completed
  | request id target fields sec _ _ => exact valid.sendRequest c id target fields sec
  | headers _ _ _ _ _ allowed => exact valid.sendHeaders c allowed
  | data _ _ _ allowed => exact valid.sendData c allowed
  | finishSending _ _ _ allowed => exact valid.finishSending c client direction allowed
  | promise parent push fields sec _ _ => exact valid.sendPromise c parent push fields sec
  | openPush id push _ => exact valid.openPush id push
  | increasePush push allowed => exact valid.increasePush push allowed.2.2.2.2
  | cancelPush push _ => exact valid.cancelPush c push
  | cancelReceivedPush push _ => exact valid.rejectPush c push
  | cancelRequest id error _ => exact valid.cancelStream c id error _
  | stopReading _ _ allowed => exact valid.stopReading c allowed
  | goaway bound _ => exact valid.sendGoaway c bound
  | encode instruction _ table _ => exact valid
  | feedbackOne _ _ allowed => exact valid.feedbackOne _ allowed
  | unknownFrame => exact valid
  | unknownStream id kind bytes error _ => exact valid.openUnknown id kind bytes error
  | tick | activity => exact valid
  | earlyOutcome _ accepted _ _ => exact valid.earlyOutcome c accepted
  | earlyRestarted _ epoch _ _ _ _ => exact DeliveredBy.earlyRestarted known c _ epoch
  | expirePush push row found _ _ _ =>
      split
      · exact valid
      · exact (valid.putSame push row { row with cancelled := true } found rfl).cancelStream c _ .requestCancelled
  | excessive | keepalive | idleClose | gracefulClose | abortConnection => exact valid
  | transportClosed cause _ => exact valid
  | tunnelFailure id _ => exact valid.cancelStream c id .connect
  | originInvalid =>
      apply DeliveredBy.emit
      apply DeliveredBy.fold (state := { before with originUsable := false }) valid
      intro next push holds
      exact holds.rejectPush c push
  | fallback | drain => exact valid

theorem DeliveredBy.completeResponse {known : Nat → Nat → Prop} {c : Config}
    {state next : Connection} (valid : DeliveredBy known state)
    (client : c.role = .client) (direction : PushDirection c state)
    {id : Nat} {fields : List FieldLine} {sec : Section} {body : Bytes}
    (accepted : Http3Engine.completeResponse c state id fields sec body = some next) :
    DeliveredBy known next := by
  unfold Http3Engine.completeResponse at accepted
  cases headers : Http3Engine.sendHeaders c state id fields sec true with
  | none => simp [headers] at accepted
  | some headerState =>
    have headerValid := valid.sendHeaders c headers
    have headerDirection := direction.sendHeaders headers
    simp only [headers, Option.bind_eq_bind, Option.bind_some] at accepted
    cases found : headerState.streams id with
    | none => simp [found] at accepted
    | some row =>
      simp only [found, Option.bind_some] at accepted
      split at accepted
      · cases accepted
      · split at accepted
        · exact headerValid.finishSending c client headerDirection accepted
        · cases data : Http3Engine.sendData c headerState id body with
          | none => simp [data] at accepted
          | some sent =>
            exact (headerValid.sendData c data).finishSending c client (headerDirection.sendData data)
              (by simpa only [data, Option.bind_some] using accepted)

theorem DeliveredBy.result {known : Nat → Nat → Prop} {c : Config}
    {before after : Connection} {event : Event} (valid : DeliveredBy known before)
    (client : c.role = .client) (direction : PushDirection c before)
    (completed : ∀ push, PushFinishEvent before event push → known before.epoch push)
    (transition : Result c before event after) : DeliveredBy known after := by
  cases transition with
  | core _ step => exact valid.core client direction completed step
  | escalate => exact valid
  | errorResponse next id row status fields sec clean core _ _ _ _ _ _ _ _ _ _ _ =>
      have nextValid := valid.core client direction completed core
      apply DeliveredBy.afterSendSection
      exact nextValid
  | finalInsteadOfContinue next base response id fields sec body core continued baseState accepted =>
      have nextValid := valid.core client direction completed core
      have nextDirection := direction.core core
      subst base
      exact DeliveredBy.completeResponse (state := { next with lower := before.lower })
        nextValid client nextDirection accepted
  | otherOversizedStatus next id row status fields sec added core _ _ _ _ _ _ _ _ =>
      have nextValid := valid.core client direction completed core
      apply DeliveredBy.afterSendSection
      exact nextValid
  | cancelAfterReset id row error input _ _ _ _ _ _ =>
      exact (valid.receiveReset c id error).cancelStream c id _ _

theorem DeliveredBy.wireChoices {known : Nat → Nat → Prop} {before result chosen : Connection}
    (valid : DeliveredBy known result) (choices : WireChoices before result chosen) : DeliveredBy known chosen := by
  rcases choices with rfl | ⟨_, _, _, _, _, rfl⟩ <;> exact valid

theorem DeliveredBy.closeNotifications {known : Nat → Nat → Prop} {after : Connection}
    (valid : DeliveredBy known after) (c : Config) (before : Connection) :
    DeliveredBy known (Http3Engine.closeNotifications c before after) := by
  classical
  unfold Http3Engine.closeNotifications
  split
  · apply valid.fold
    intro next id good
    split <;> exact good
  · exact valid

theorem DeliveredBy.step {known : Nat → Nat → Prop} {c : Config}
    {before after : Connection} {event : Event} (valid : DeliveredBy known before)
    (client : c.role = .client) (direction : PushDirection c before)
    (completed : ∀ push, PushFinishEvent before event push → known before.epoch push)
    (transition : Step c before event after) : DeliveredBy known after := by
  rcases transition with ⟨_, _, intermediate, chosen, result, choices, rfl⟩ |
    ⟨lower, upper, _, _, _, _, rfl⟩
  · exact ((valid.result client direction completed result).wireChoices choices).closeNotifications c before
  · exact valid

theorem DeliveredBy.run {known : Nat → Nat → Prop} {c : Config} {before after : Connection}
    {events : List Event} (valid : DeliveredBy known before) (client : c.role = .client)
    (direction : PushDirection c before) (execution : Run c before events after) :
    DeliveredBy (fun epoch push => known epoch push ∨ CompletedDuring c before events after epoch push) after := by
  induction execution generalizing known with
  | nil => exact valid.mono (fun _ _ proof => Or.inl proof)
  | cons before next final event rest transition tail ih =>
    let extended := fun epoch push => known epoch push ∨
      epoch = before.epoch ∧ PushFinishEvent before event push
    have extendedValid : DeliveredBy extended before := valid.mono (fun _ _ proof => Or.inl proof)
    have nextValid := extendedValid.step client direction (fun push source => Or.inr ⟨rfl, source⟩) transition
    have finalValid := ih nextValid (direction.step transition)
    apply finalValid.mono
    intro epoch push evidence
    rcases evidence with old | later
    · rcases old with old | ⟨rfl, source⟩
      · exact Or.inl old
      · exact Or.inr (.here transition tail source)
    · exact Or.inr (.later transition later)

theorem run_push_completion {c : Config} {negotiated : Negotiated} {events : List Event}
    {state : Connection} (execution : Run c (initial c negotiated) events state)
    (client : c.role = .client) {push : Nat} {previous : Push}
    (found : state.pushes push = some previous) (delivered : previous.delivered = true) :
    CompletedDuring c (initial c negotiated) events state state.epoch push := by
  have valid := (initial_delivered_by c negotiated (fun _ _ => False)).run client
    (initial_push_direction c negotiated) execution
  exact (valid.delivered push previous found delivered).resolve_left id

/-- Permission-complement tombstones come from completed pushes in this
epoch, even after the stream and the retained promise have been removed. -/
theorem run_discarded_completion {c : Config} {negotiated : Negotiated} {events : List Event}
    {state : Connection} (execution : Run c (initial c negotiated) events state)
    (client : c.role = .client) {push : Nat} (discarded : DiscardedPush state push) :
    CompletedDuring c (initial c negotiated) events state state.epoch push := by
  have valid := (initial_delivered_by c negotiated (fun _ _ => False)).run client
    (initial_push_direction c negotiated) execution
  exact (valid.discarded push discarded).resolve_left id

#print axioms DeliveredBy.core
#print axioms DeliveredBy.step
#print axioms run_push_completion
#print axioms run_discarded_completion

end Http3Engine.Refinement
