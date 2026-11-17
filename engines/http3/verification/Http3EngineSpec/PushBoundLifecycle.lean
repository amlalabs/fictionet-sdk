import Http3EngineSpec.PushBound

namespace Http3Engine.Refinement

theorem PushBound.retireStream {c : Config} {state : Connection} (valid : PushBound c state)
    (id : Nat) : PushBound c (Http3Engine.retireStream state id) := valid

theorem PushBound.retirePush {c : Config} {state : Connection} (valid : PushBound c state)
    (push : Nat) : PushBound c (Http3Engine.retirePush state push) := by
  intro client other previous found stream
  simp only [Http3Engine.retirePush] at found
  split at found
  · cases found
  · exact valid client other previous found stream

theorem PushBound.afterSendSection {c : Config} {state : Connection} (valid : PushBound c state)
    (id : Nat) (sec : Section) : PushBound c (Http3Engine.afterSendSection c state id sec) := by
  unfold Http3Engine.afterSendSection
  split
  · exact valid
  · split <;> exact valid

theorem PushBound.receiveEncoder {c : Config} {state : Connection} (valid : PushBound c state)
    (id : Nat) (instruction : EncoderInstr) :
    PushBound c (Http3Engine.receiveEncoder c state id instruction) := by
  unfold Http3Engine.receiveEncoder
  split
  · exact valid
  · split <;> exact valid

theorem PushBound.receiveDecoder {c : Config} {state : Connection} (valid : PushBound c state)
    (id : Nat) (instruction : DecoderInstr) : PushBound c (Http3Engine.receiveDecoder state id instruction) := by
  unfold Http3Engine.receiveDecoder
  split
  · exact valid
  · split <;> exact valid

theorem PushBound.flushFeedback {c : Config} {state : Connection} (valid : PushBound c state) :
    PushBound c (Http3Engine.flushFeedback state) := by
  unfold Http3Engine.flushFeedback
  split
  · exact valid
  · split
    · dsimp only
      split <;> exact valid
    · exact valid

theorem PushBound.feedbackOne {c : Config} {state next : Connection} (valid : PushBound c state)
    (instruction : DecoderInstr) (accepted : Http3Engine.feedbackOne state instruction = some next) :
    PushBound c next := by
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

theorem PushBound.requestCritical {c : Config} {state : Connection} (valid : PushBound c state)
    (kind : Critical) : PushBound c (Http3Engine.requestCritical state kind) := valid

theorem PushBound.requestStartup {c : Config} {state : Connection} (valid : PushBound c state) :
    PushBound c (Http3Engine.requestStartup state) := by
  unfold Http3Engine.requestStartup
  split
  · exact valid
  · split <;> exact valid

theorem PushBound.startup {c : Config} {state : Connection} (valid : PushBound c state)
    (kind : Critical) (id : Nat) : PushBound c (Http3Engine.startup c state kind id) := by
  cases kind <;> exact valid

theorem PushBound.startupFailed {c : Config} {state : Connection} (valid : PushBound c state)
    (reason : Http3Stream.OpenFailure) : PushBound c (Http3Engine.startupFailed state reason) := by
  cases reason <;> exact valid

theorem PushBound.allocate {c : Config} {state : Connection} (valid : PushBound c state)
    (direction : Http3Stream.Direction) : PushBound c (Http3Engine.allocate state direction) := by
  cases direction <;> exact valid

theorem PushBound.allocationComplete {c : Config} {state : Connection} (valid : PushBound c state)
    (request : Http3Stream.OpenRequest) (id : Nat) : PushBound c (Http3Engine.allocationComplete state request id) := by
  unfold Http3Engine.allocationComplete
  cases request.direction <;> exact valid

theorem PushBound.allocationFailed {c : Config} {state : Connection} (valid : PushBound c state)
    (request : Http3Stream.OpenRequest) (reason : Http3Stream.OpenFailure) :
    PushBound c (Http3Engine.allocationFailed state request reason) := by
  unfold Http3Engine.allocationFailed
  cases request.direction <;> exact valid

theorem PushBound.abandonAllocation {c : Config} {state : Connection} (valid : PushBound c state)
    (direction : Http3Stream.Direction) (id : Nat) : PushBound c (Http3Engine.abandonAllocation state direction id) := by
  cases direction <;> exact valid

theorem PushBound.earlyOutcome {c : Config} {state : Connection} (valid : PushBound c state)
    (accepted : Bool) (_pending : state.earlyPending = true) :
    PushBound c (Http3Engine.earlyOutcome c state accepted) := by
  unfold Http3Engine.earlyOutcome
  repeat' split
  all_goals exact valid

theorem PushBound.earlyRestarted (c : Config) (state : Connection) (epoch : Nat) :
    PushBound c (Http3Engine.earlyRestarted c state epoch) := by
  simp [PushBound, Http3Engine.earlyRestarted, initial]

theorem PushBound.providerClosed {c : Config} {state : Connection} (valid : PushBound c state)
    (cause : Http3Stream.CloseCause) : PushBound c (Http3Engine.providerClosed c state cause) := valid

#print axioms PushBound.startup
#print axioms PushBound.feedbackOne
#print axioms PushBound.earlyOutcome
#print axioms PushBound.earlyRestarted

end Http3Engine.Refinement

