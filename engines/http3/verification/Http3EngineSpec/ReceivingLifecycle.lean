import Http3EngineSpec.ReceivingInvariant

namespace Http3Engine.Refinement

theorem ReceivingState.retireStream {state : Connection} (valid : ReceivingState state)
    (id : Nat) : ReceivingState (Http3Engine.retireStream state id) := by
  intro other row found
  simp only [Http3Engine.retireStream] at found
  split at found
  · cases found
  · exact valid other row found

theorem ReceivingState.retirePush {state : Connection} (valid : ReceivingState state)
    (push : Nat) : ReceivingState (Http3Engine.retirePush state push) := valid

theorem ReceivingState.afterSendSection {state : Connection} (valid : ReceivingState state)
    (c : Config) (id : Nat) (sec : Section) : ReceivingState (Http3Engine.afterSendSection c state id sec) := by
  unfold Http3Engine.afterSendSection
  split
  · exact valid
  · split <;> exact valid

theorem ReceivingState.receiveEncoder {state : Connection} (valid : ReceivingState state)
    (c : Config) (id : Nat) (instruction : EncoderInstr) :
    ReceivingState (Http3Engine.receiveEncoder c state id instruction) := by
  unfold Http3Engine.receiveEncoder
  split
  · exact valid
  · split <;> exact valid

theorem ReceivingState.receiveDecoder {state : Connection} (valid : ReceivingState state)
    (id : Nat) (instruction : DecoderInstr) : ReceivingState (Http3Engine.receiveDecoder state id instruction) := by
  unfold Http3Engine.receiveDecoder
  split
  · exact valid
  · split <;> exact valid

theorem ReceivingState.flushFeedback {state : Connection} (valid : ReceivingState state) :
    ReceivingState (Http3Engine.flushFeedback state) := by
  unfold Http3Engine.flushFeedback
  split
  · exact valid
  · split
    · dsimp only
      split <;> exact valid
    · exact valid

theorem ReceivingState.feedbackOne {state next : Connection} (valid : ReceivingState state)
    (instruction : DecoderInstr) (accepted : Http3Engine.feedbackOne state instruction = some next) :
    ReceivingState next := by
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

theorem ReceivingState.requestCritical {state : Connection} (valid : ReceivingState state)
    (kind : Critical) : ReceivingState (Http3Engine.requestCritical state kind) := valid

theorem ReceivingState.requestStartup {state : Connection} (valid : ReceivingState state) :
    ReceivingState (Http3Engine.requestStartup state) := by
  unfold Http3Engine.requestStartup
  split
  · exact valid
  · split <;> exact valid

theorem ReceivingState.startup {state : Connection} (valid : ReceivingState state)
    (c : Config) (kind : Critical) (id : Nat) : ReceivingState (Http3Engine.startup c state kind id) := by
  cases kind <;> unfold Http3Engine.startup <;>
    apply ReceivingState.putStream valid <;>
    exact empty_received_declaration _ rfl

theorem ReceivingState.startupFailed {state : Connection} (valid : ReceivingState state)
    (reason : Http3Stream.OpenFailure) : ReceivingState (Http3Engine.startupFailed state reason) := by
  cases reason <;> exact valid

theorem ReceivingState.allocate {state : Connection} (valid : ReceivingState state)
    (direction : Http3Stream.Direction) : ReceivingState (Http3Engine.allocate state direction) := by
  cases direction <;> exact valid

theorem ReceivingState.allocationComplete {state : Connection} (valid : ReceivingState state)
    (request : Http3Stream.OpenRequest) (id : Nat) : ReceivingState (Http3Engine.allocationComplete state request id) := by
  unfold Http3Engine.allocationComplete
  cases request.direction <;> exact valid

theorem ReceivingState.allocationFailed {state : Connection} (valid : ReceivingState state)
    (request : Http3Stream.OpenRequest) (reason : Http3Stream.OpenFailure) :
    ReceivingState (Http3Engine.allocationFailed state request reason) := by
  unfold Http3Engine.allocationFailed
  cases request.direction <;> exact valid

theorem ReceivingState.abandonAllocation {state : Connection} (valid : ReceivingState state)
    (direction : Http3Stream.Direction) (id : Nat) : ReceivingState (Http3Engine.abandonAllocation state direction id) := by
  cases direction <;> exact valid

theorem ReceivingState.earlyOutcome {state : Connection} (valid : ReceivingState state)
    (c : Config) (accepted : Bool) : ReceivingState (Http3Engine.earlyOutcome c state accepted) := by
  unfold Http3Engine.earlyOutcome
  split
  · exact valid
  · split <;> exact valid

theorem ReceivingState.earlyRestarted (c : Config) (state : Connection) (epoch : Nat) :
    ReceivingState (Http3Engine.earlyRestarted c state epoch) :=
  initial_receiving_state c { state.negotiated with earlyAttempted := false, earlyAccepted := false }

theorem ReceivingState.providerClosed {state : Connection} (valid : ReceivingState state)
    (c : Config) (cause : Http3Stream.CloseCause) : ReceivingState (Http3Engine.providerClosed c state cause) := valid

#print axioms ReceivingState.startup
#print axioms ReceivingState.feedbackOne
#print axioms ReceivingState.earlyRestarted

end Http3Engine.Refinement
