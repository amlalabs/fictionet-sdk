import Http3EngineSpec.ResponseInvariant

namespace Http3Engine.Refinement

theorem ResponseState.retireStream {state : Connection} (valid : ResponseState state)
    (id : Nat) : ResponseState (Http3Engine.retireStream state id) := by
  intro other row found
  simp only [Http3Engine.retireStream] at found
  split at found
  · cases found
  · exact valid other row found

theorem ResponseState.retirePush {state : Connection} (valid : ResponseState state)
    (push : Nat) : ResponseState (Http3Engine.retirePush state push) := valid

theorem ResponseState.afterSendSection {state : Connection} (valid : ResponseState state)
    (c : Config) (id : Nat) (sec : Section) : ResponseState (Http3Engine.afterSendSection c state id sec) := by
  unfold Http3Engine.afterSendSection
  split
  · exact valid
  · split <;> exact valid

theorem ResponseState.receiveEncoder {state : Connection} (valid : ResponseState state)
    (c : Config) (id : Nat) (instruction : EncoderInstr) :
    ResponseState (Http3Engine.receiveEncoder c state id instruction) := by
  unfold Http3Engine.receiveEncoder
  split
  · exact valid
  · split <;> exact valid

theorem ResponseState.receiveDecoder {state : Connection} (valid : ResponseState state)
    (id : Nat) (instruction : DecoderInstr) : ResponseState (Http3Engine.receiveDecoder state id instruction) := by
  unfold Http3Engine.receiveDecoder
  split
  · exact valid
  · split <;> exact valid

theorem ResponseState.flushFeedback {state : Connection} (valid : ResponseState state) :
    ResponseState (Http3Engine.flushFeedback state) := by
  unfold Http3Engine.flushFeedback
  split
  · exact valid
  · split
    · dsimp only
      split <;> exact valid
    · exact valid

theorem ResponseState.feedbackOne {state next : Connection} (valid : ResponseState state)
    (instruction : DecoderInstr) (accepted : Http3Engine.feedbackOne state instruction = some next) :
    ResponseState next := by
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

theorem ResponseState.requestCritical {state : Connection} (valid : ResponseState state)
    (kind : Critical) : ResponseState (Http3Engine.requestCritical state kind) := valid

theorem ResponseState.requestStartup {state : Connection} (valid : ResponseState state) :
    ResponseState (Http3Engine.requestStartup state) := by
  unfold Http3Engine.requestStartup
  split
  · exact valid
  · split <;> exact valid

theorem ResponseState.startup {state : Connection} (valid : ResponseState state)
    (c : Config) (kind : Critical) (id : Nat) : ResponseState (Http3Engine.startup c state kind id) := by
  cases kind <;> unfold Http3Engine.startup <;>
    apply ResponseState.putStream valid <;>
    exact empty_checked_receiving _ rfl

theorem ResponseState.startupFailed {state : Connection} (valid : ResponseState state)
    (reason : Http3Stream.OpenFailure) : ResponseState (Http3Engine.startupFailed state reason) := by
  cases reason <;> exact valid

theorem ResponseState.allocate {state : Connection} (valid : ResponseState state)
    (direction : Http3Stream.Direction) : ResponseState (Http3Engine.allocate state direction) := by
  cases direction <;> exact valid

theorem ResponseState.allocationComplete {state : Connection} (valid : ResponseState state)
    (request : Http3Stream.OpenRequest) (id : Nat) : ResponseState (Http3Engine.allocationComplete state request id) := by
  unfold Http3Engine.allocationComplete
  cases request.direction <;> exact valid

theorem ResponseState.allocationFailed {state : Connection} (valid : ResponseState state)
    (request : Http3Stream.OpenRequest) (reason : Http3Stream.OpenFailure) :
    ResponseState (Http3Engine.allocationFailed state request reason) := by
  unfold Http3Engine.allocationFailed
  cases request.direction <;> exact valid

theorem ResponseState.abandonAllocation {state : Connection} (valid : ResponseState state)
    (direction : Http3Stream.Direction) (id : Nat) : ResponseState (Http3Engine.abandonAllocation state direction id) := by
  cases direction <;> exact valid

theorem ResponseState.earlyOutcome {state : Connection} (valid : ResponseState state)
    (c : Config) (accepted : Bool) : ResponseState (Http3Engine.earlyOutcome c state accepted) := by
  unfold Http3Engine.earlyOutcome
  split
  · exact valid
  · split <;> exact valid

theorem ResponseState.earlyRestarted (c : Config) (state : Connection) (epoch : Nat) :
    ResponseState (Http3Engine.earlyRestarted c state epoch) :=
  initial_response_state c { state.negotiated with earlyAttempted := false, earlyAccepted := false }

theorem ResponseState.providerClosed {state : Connection} (valid : ResponseState state)
    (c : Config) (cause : Http3Stream.CloseCause) : ResponseState (Http3Engine.providerClosed c state cause) := valid

#print axioms ResponseState.startup
#print axioms ResponseState.feedbackOne
#print axioms ResponseState.earlyRestarted

end Http3Engine.Refinement
