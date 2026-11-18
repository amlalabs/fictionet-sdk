import Http3EngineSpec.PromiseContinuity

namespace Http3Engine.Refinement

theorem PromiseContinuity.retireStream (state : Connection) (id : Nat) :
    PromiseContinuity state (Http3Engine.retireStream state id) := .keep rfl rfl rfl rfl

theorem PromiseContinuity.afterSendSection (c : Config) (state : Connection) (id : Nat) (sec : Section) :
    PromiseContinuity state (Http3Engine.afterSendSection c state id sec) := by
  unfold Http3Engine.afterSendSection
  split
  · exact .keep rfl rfl rfl rfl
  · split <;> exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.receiveEncoder (c : Config) (state : Connection) (id : Nat) (instruction : EncoderInstr) :
    PromiseContinuity state (Http3Engine.receiveEncoder c state id instruction) := by
  unfold Http3Engine.receiveEncoder
  split
  · exact .keep rfl rfl rfl rfl
  · split <;> exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.receiveDecoder (state : Connection) (id : Nat) (instruction : DecoderInstr) :
    PromiseContinuity state (Http3Engine.receiveDecoder state id instruction) := by
  unfold Http3Engine.receiveDecoder
  split
  · exact .keep rfl rfl rfl rfl
  · split <;> exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.flushFeedback (state : Connection) :
    PromiseContinuity state (Http3Engine.flushFeedback state) := by
  unfold Http3Engine.flushFeedback
  split
  · exact .keep rfl rfl rfl rfl
  · split
    · dsimp only
      split <;> exact .keep rfl rfl rfl rfl
    · exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.feedbackOne {state next : Connection} (instruction : DecoderInstr)
    (accepted : Http3Engine.feedbackOne state instruction = some next) : PromiseContinuity state next := by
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
      · cases accepted; exact .keep rfl rfl rfl rfl
    all_goals
      simp only [Option.bind] at accepted
      split at accepted
      · cases accepted
      · rename_i item found
        rcases item with ⟨owed, required⟩
        simp only at accepted
        split at accepted
        · cases accepted
        · cases accepted; exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.requestCritical (state : Connection) (kind : Critical) :
    PromiseContinuity state (Http3Engine.requestCritical state kind) := .keep rfl rfl rfl rfl

theorem PromiseContinuity.requestStartup (state : Connection) :
    PromiseContinuity state (Http3Engine.requestStartup state) := by
  unfold Http3Engine.requestStartup
  split
  · exact .keep rfl rfl rfl rfl
  · split <;> exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.startup (c : Config) (state : Connection) (kind : Critical) (id : Nat) :
    PromiseContinuity state (Http3Engine.startup c state kind id) := by
  cases kind <;> exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.startupFailed (state : Connection) (reason : Http3Stream.OpenFailure) :
    PromiseContinuity state (Http3Engine.startupFailed state reason) := by
  cases reason <;> exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.allocate (state : Connection) (direction : Http3Stream.Direction) :
    PromiseContinuity state (Http3Engine.allocate state direction) := by
  cases direction <;> exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.allocationComplete (state : Connection) (request : Http3Stream.OpenRequest) (id : Nat) :
    PromiseContinuity state (Http3Engine.allocationComplete state request id) := by
  unfold Http3Engine.allocationComplete
  cases request.direction <;> exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.allocationFailed (state : Connection) (request : Http3Stream.OpenRequest)
    (reason : Http3Stream.OpenFailure) : PromiseContinuity state (Http3Engine.allocationFailed state request reason) := by
  unfold Http3Engine.allocationFailed
  cases request.direction <;> exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.abandonAllocation (state : Connection) (direction : Http3Stream.Direction) (id : Nat) :
    PromiseContinuity state (Http3Engine.abandonAllocation state direction id) := by
  cases direction <;> exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.earlyOutcome (c : Config) (state : Connection) (accepted : Bool) :
    PromiseContinuity state (Http3Engine.earlyOutcome c state accepted) := by
  unfold Http3Engine.earlyOutcome
  repeat' split
  all_goals exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.earlyRestarted (c : Config) (state : Connection) (epoch : Nat)
    (newer : state.epoch < epoch) : PromiseContinuity state (Http3Engine.earlyRestarted c state epoch) := by
  constructor
  · exact Nat.le_of_lt newer
  · intro same
    have : state.epoch = epoch := same
    omega
  · intro same
    have : state.epoch = epoch := same
    omega
  · intro _
    simp [LinkedPermission, Http3Engine.earlyRestarted, initial]
  · exact .earlyRestarted c state epoch newer

theorem PromiseContinuity.providerClosed (c : Config) (state : Connection) (cause : Http3Stream.CloseCause) :
    PromiseContinuity state (Http3Engine.providerClosed c state cause) := .keep rfl rfl rfl rfl

#print axioms PromiseContinuity.feedbackOne
#print axioms PromiseContinuity.earlyRestarted

end Http3Engine.Refinement
