import Http3EngineSpec.PushDirection

namespace Http3Engine.Refinement

theorem PushDirection.retireStream {c : Config} {state : Connection} (valid : PushDirection c state)
    (id : Nat) : PushDirection c (Http3Engine.retireStream state id) := by
  intro other row found
  simp only [Http3Engine.retireStream] at found
  split at found
  · cases found
  · exact valid other row found

theorem PushDirection.afterSendSection {c : Config} {state : Connection} (valid : PushDirection c state)
    (id : Nat) (sec : Section) : PushDirection c (Http3Engine.afterSendSection c state id sec) := by
  unfold Http3Engine.afterSendSection
  split
  · exact valid
  · split <;> exact valid

theorem PushDirection.receiveEncoder {c : Config} {state : Connection} (valid : PushDirection c state)
    (id : Nat) (instruction : EncoderInstr) : PushDirection c (Http3Engine.receiveEncoder c state id instruction) := by
  unfold Http3Engine.receiveEncoder
  split
  · exact valid
  · split <;> exact valid

theorem PushDirection.receiveDecoder {c : Config} {state : Connection} (valid : PushDirection c state)
    (id : Nat) (instruction : DecoderInstr) : PushDirection c (Http3Engine.receiveDecoder state id instruction) := by
  unfold Http3Engine.receiveDecoder
  split
  · exact valid
  · split <;> exact valid

theorem PushDirection.flushFeedback {c : Config} {state : Connection} (valid : PushDirection c state) :
    PushDirection c (Http3Engine.flushFeedback state) := by
  unfold Http3Engine.flushFeedback
  split
  · exact valid
  · split
    · dsimp only
      split <;> exact valid
    · exact valid

theorem PushDirection.feedbackOne {c : Config} {state next : Connection} (valid : PushDirection c state)
    (instruction : DecoderInstr) (accepted : Http3Engine.feedbackOne state instruction = some next) :
    PushDirection c next := by
  unfold Http3Engine.feedbackOne at accepted
  cases opened : state.localDecoder with
  | none => simp [opened] at accepted
  | some id =>
    simp only [opened, bind, Option.bind_some] at accepted
    cases instruction
    case insertCountIncrement amount =>
      simp only at accepted
      split at accepted
      · cases accepted
      · cases accepted; exact valid
    all_goals
      simp only [Option.bind] at accepted
      split at accepted
      · cases accepted
      · rename_i item found
        rcases item with ⟨owed, required⟩
        simp only at accepted
        split at accepted
        · cases accepted
        · cases accepted; exact valid

theorem PushDirection.requestStartup {c : Config} {state : Connection} (valid : PushDirection c state) :
    PushDirection c (Http3Engine.requestStartup state) := by
  unfold Http3Engine.requestStartup
  split
  · exact valid
  · split <;> exact valid

theorem PushDirection.startup {c : Config} {state : Connection} (valid : PushDirection c state)
    (kind : Critical) (id : Nat) : PushDirection c (Http3Engine.startup c state kind id) := by
  cases kind <;> unfold Http3Engine.startup <;>
    apply PushDirection.putStream valid <;> simp [ClientPushRow]

theorem PushDirection.startupFailed {c : Config} {state : Connection} (valid : PushDirection c state)
    (reason : Http3Stream.OpenFailure) : PushDirection c (Http3Engine.startupFailed state reason) := by
  cases reason <;> exact valid

theorem PushDirection.allocate {c : Config} {state : Connection} (valid : PushDirection c state)
    (direction : Http3Stream.Direction) : PushDirection c (Http3Engine.allocate state direction) := by
  cases direction <;> exact valid

theorem PushDirection.allocationComplete {c : Config} {state : Connection} (valid : PushDirection c state)
    (request : Http3Stream.OpenRequest) (id : Nat) : PushDirection c (Http3Engine.allocationComplete state request id) := by
  unfold Http3Engine.allocationComplete
  cases request.direction <;> exact valid

theorem PushDirection.allocationFailed {c : Config} {state : Connection} (valid : PushDirection c state)
    (request : Http3Stream.OpenRequest) (reason : Http3Stream.OpenFailure) :
    PushDirection c (Http3Engine.allocationFailed state request reason) := by
  unfold Http3Engine.allocationFailed
  cases request.direction <;> exact valid

theorem PushDirection.abandonAllocation {c : Config} {state : Connection} (valid : PushDirection c state)
    (direction : Http3Stream.Direction) (id : Nat) : PushDirection c (Http3Engine.abandonAllocation state direction id) := by
  cases direction <;> exact valid

theorem PushDirection.earlyOutcome {c : Config} {state : Connection} (valid : PushDirection c state)
    (accepted : Bool) : PushDirection c (Http3Engine.earlyOutcome c state accepted) := by
  unfold Http3Engine.earlyOutcome
  split
  · exact valid
  · split <;> exact valid

theorem PushDirection.earlyRestarted (c : Config) (state : Connection) (epoch : Nat) :
    PushDirection c (Http3Engine.earlyRestarted c state epoch) :=
  initial_push_direction c { state.negotiated with earlyAttempted := false, earlyAccepted := false }

theorem PushDirection.peerOpen {c : Config} {state : Connection} (valid : PushDirection c state)
    (id : Nat) : PushDirection c (Http3Engine.peerOpen c state id) := by
  classical
  unfold Http3Engine.peerOpen
  generalize (if c.role = .client then 0 else 1) = initiator
  split
  · exact valid
  · split
    · exact valid
    · split
      · split
        · apply PushDirection.cancelStream
          apply valid.putStream
          simp [ClientPushRow]
        · apply valid.putStream
          simp [ClientPushRow]
      · exact valid.putStream _ _ (ClientPushRow.closed _ _ rfl)

theorem PushDirection.peerPrefix {c : Config} {state : Connection} (valid : PushDirection c state)
    (id kind : Nat) (stopUnknown : Bool) : PushDirection c (Http3Engine.peerPrefix c state id kind stopUnknown) := by
  classical
  unfold Http3Engine.peerPrefix
  split
  · exact valid
  · rename_i row found
    have direction := valid id row found
    split
    · exact valid
    · rename_i typed
      have kindPrefix : row.kind = .prefix := Classical.not_not.mp typed
      split
      · split
        · exact valid
        · apply valid.putStream
          simp [ClientPushRow]
      · split
        · exact valid
        · apply valid.putStream
          intro client _
          exact direction client (Or.inl kindPrefix)
      · split
        · exact valid
        · apply valid.putStream
          simp [ClientPushRow]
      · split
        · exact valid
        · apply valid.putStream
          simp [ClientPushRow]
      · apply valid.putStream
        simp [ClientPushRow]

theorem PushDirection.peerPushId {c : Config} {state : Connection} (valid : PushDirection c state)
    (id push : Nat) : PushDirection c (Http3Engine.peerPushId c state id push) := by
  classical
  unfold Http3Engine.peerPushId
  split
  · exact valid
  · rename_i row found
    have direction := valid id row found
    split
    · exact valid
    · rename_i typed
      have kindPrefix : row.kind = .pushPrefix := by tauto
      split
      · exact valid
      · dsimp only
        split
        · exact valid
        · split
          · apply PushDirection.cancelStream
            apply PushDirection.putStream
            · exact valid
            · intro client _
              exact direction client (Or.inr (Or.inl kindPrefix))
          · apply PushDirection.putStream
            · exact valid
            · intro client _
              exact direction client (Or.inr (Or.inl kindPrefix))

#print axioms PushDirection.startup
#print axioms PushDirection.peerPrefix
#print axioms PushDirection.peerPushId

end Http3Engine.Refinement
