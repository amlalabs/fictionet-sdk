import Http3EngineSpec.PromiseGrant

namespace Http3Engine.Refinement

theorem PromiseGrant.retireStream {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (id : Nat) : PromiseGrant c (Http3Engine.retireStream state id) := valid

theorem PromiseGrant.retirePush {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (push : Nat) : PromiseGrant c (Http3Engine.retirePush state push) := by
  intro other previous found
  simp only [Http3Engine.retirePush] at found
  split at found
  · cases found
  · exact valid other previous found

theorem PromiseGrant.afterSendSection {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (id : Nat) (sec : Section) : PromiseGrant c (Http3Engine.afterSendSection c state id sec) := by
  unfold Http3Engine.afterSendSection
  split
  · exact valid
  · split <;> exact valid

theorem PromiseGrant.receiveEncoder {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (id : Nat) (instruction : EncoderInstr) :
    PromiseGrant c (Http3Engine.receiveEncoder c state id instruction) := by
  unfold Http3Engine.receiveEncoder
  split
  · exact valid
  · split <;> exact valid

theorem PromiseGrant.receiveDecoder {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (id : Nat) (instruction : DecoderInstr) :
    PromiseGrant c (Http3Engine.receiveDecoder state id instruction) := by
  unfold Http3Engine.receiveDecoder
  split
  · exact valid
  · split <;> exact valid

theorem PromiseGrant.flushFeedback {c : Config} {state : Connection} (valid : PromiseGrant c state) :
    PromiseGrant c (Http3Engine.flushFeedback state) := by
  unfold Http3Engine.flushFeedback
  split
  · exact valid
  · split
    · dsimp only
      split <;> exact valid
    · exact valid

theorem PromiseGrant.feedbackOne {c : Config} {state next : Connection} (valid : PromiseGrant c state)
    (instruction : DecoderInstr) (accepted : Http3Engine.feedbackOne state instruction = some next) :
    PromiseGrant c next := by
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

theorem PromiseGrant.requestCritical {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (kind : Critical) : PromiseGrant c (Http3Engine.requestCritical state kind) := valid

theorem PromiseGrant.requestStartup {c : Config} {state : Connection} (valid : PromiseGrant c state) :
    PromiseGrant c (Http3Engine.requestStartup state) := by
  unfold Http3Engine.requestStartup
  split
  · exact valid
  · split <;> exact valid

theorem PromiseGrant.startup {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (kind : Critical) (id : Nat) : PromiseGrant c (Http3Engine.startup c state kind id) := by
  cases kind <;> exact valid

theorem PromiseGrant.startupFailed {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (reason : Http3Stream.OpenFailure) : PromiseGrant c (Http3Engine.startupFailed state reason) := by
  cases reason <;> exact valid

theorem PromiseGrant.allocate {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (direction : Http3Stream.Direction) : PromiseGrant c (Http3Engine.allocate state direction) := by
  cases direction <;> exact valid

theorem PromiseGrant.allocationComplete {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (request : Http3Stream.OpenRequest) (id : Nat) :
    PromiseGrant c (Http3Engine.allocationComplete state request id) := by
  unfold Http3Engine.allocationComplete
  cases request.direction <;> exact valid

theorem PromiseGrant.allocationFailed {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (request : Http3Stream.OpenRequest) (reason : Http3Stream.OpenFailure) :
    PromiseGrant c (Http3Engine.allocationFailed state request reason) := by
  unfold Http3Engine.allocationFailed
  cases request.direction <;> exact valid

theorem PromiseGrant.abandonAllocation {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (direction : Http3Stream.Direction) (id : Nat) :
    PromiseGrant c (Http3Engine.abandonAllocation state direction id) := by
  cases direction <;> exact valid

theorem PromiseGrant.earlyOutcome {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (accepted : Bool) : PromiseGrant c (Http3Engine.earlyOutcome c state accepted) := by
  unfold Http3Engine.earlyOutcome
  repeat' split
  all_goals exact valid

theorem PromiseGrant.earlyRestarted (c : Config) (state : Connection) (epoch : Nat) :
    PromiseGrant c (Http3Engine.earlyRestarted c state epoch) := by
  simp [PromiseGrant, Http3Engine.earlyRestarted, initial]

theorem PromiseGrant.providerClosed {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (cause : Http3Stream.CloseCause) : PromiseGrant c (Http3Engine.providerClosed c state cause) := valid

#print axioms PromiseGrant.retirePush
#print axioms PromiseGrant.startup
#print axioms PromiseGrant.feedbackOne
#print axioms PromiseGrant.earlyOutcome
#print axioms PromiseGrant.earlyRestarted

end Http3Engine.Refinement
