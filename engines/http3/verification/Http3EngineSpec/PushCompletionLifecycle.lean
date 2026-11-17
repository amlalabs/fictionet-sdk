import Http3EngineSpec.PushCompletionInput

namespace Http3Engine.Refinement

theorem DeliveredBy.retireStream {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (id : Nat) :
    DeliveredBy known (Http3Engine.retireStream state id) := valid

theorem DeliveredBy.retirePush {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config) (client : c.role = .client)
    (push : Nat) (retirable : PushRetirable c state push) :
    DeliveredBy known (Http3Engine.retirePush state push) := by
  constructor
  · intro other previous found delivered
    simp only [Http3Engine.retirePush] at found
    split at found
    · cases found
    · exact valid.delivered other previous found delivered
  · intro other discarded
    by_cases equal : other = push
    · subst other
      obtain ⟨previous, found, consumed, _⟩ := retirable
      simp only [client, ite_true] at consumed
      exact valid.delivered push previous found consumed.1
    · apply valid.discarded other
      simpa [DiscardedPush, Http3Engine.retirePush, grantedPushes, equal] using discarded

theorem DeliveredBy.afterSendSection {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config) (id : Nat) (sec : Section) :
    DeliveredBy known (Http3Engine.afterSendSection c state id sec) := by
  unfold Http3Engine.afterSendSection
  split
  · exact valid
  · split <;> exact valid

theorem DeliveredBy.receiveEncoder {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config) (id : Nat) (instruction : EncoderInstr) :
    DeliveredBy known (Http3Engine.receiveEncoder c state id instruction) := by
  unfold Http3Engine.receiveEncoder
  split
  · exact valid
  · split <;> exact valid

theorem DeliveredBy.receiveDecoder {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (id : Nat) (instruction : DecoderInstr) :
    DeliveredBy known (Http3Engine.receiveDecoder state id instruction) := by
  unfold Http3Engine.receiveDecoder
  split
  · exact valid
  · split <;> exact valid

theorem DeliveredBy.flushFeedback {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) : DeliveredBy known (Http3Engine.flushFeedback state) := by
  unfold Http3Engine.flushFeedback
  split
  · exact valid
  · split
    · dsimp only
      split <;> exact valid
    · exact valid

theorem DeliveredBy.feedbackOne {known : Nat → Nat → Prop} {state next : Connection}
    (valid : DeliveredBy known state) (instruction : DecoderInstr)
    (accepted : Http3Engine.feedbackOne state instruction = some next) : DeliveredBy known next := by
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

theorem DeliveredBy.requestCritical {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (kind : Critical) :
    DeliveredBy known (Http3Engine.requestCritical state kind) := valid

theorem DeliveredBy.requestStartup {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) : DeliveredBy known (Http3Engine.requestStartup state) := by
  unfold Http3Engine.requestStartup
  split
  · exact valid
  · split <;> exact valid

theorem DeliveredBy.startup {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config) (kind : Critical) (id : Nat) :
    DeliveredBy known (Http3Engine.startup c state kind id) := by cases kind <;> exact valid

theorem DeliveredBy.startupFailed {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (reason : Http3Stream.OpenFailure) :
    DeliveredBy known (Http3Engine.startupFailed state reason) := by cases reason <;> exact valid

theorem DeliveredBy.allocate {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (direction : Http3Stream.Direction) :
    DeliveredBy known (Http3Engine.allocate state direction) := by cases direction <;> exact valid

theorem DeliveredBy.allocationComplete {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (request : Http3Stream.OpenRequest) (id : Nat) :
    DeliveredBy known (Http3Engine.allocationComplete state request id) := by
  unfold Http3Engine.allocationComplete
  cases request.direction <;> exact valid

theorem DeliveredBy.allocationFailed {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (request : Http3Stream.OpenRequest) (reason : Http3Stream.OpenFailure) :
    DeliveredBy known (Http3Engine.allocationFailed state request reason) := by
  unfold Http3Engine.allocationFailed
  cases request.direction <;> exact valid

theorem DeliveredBy.abandonAllocation {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (direction : Http3Stream.Direction) (id : Nat) :
    DeliveredBy known (Http3Engine.abandonAllocation state direction id) := by cases direction <;> exact valid

theorem DeliveredBy.earlyOutcome {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config) (accepted : Bool) :
    DeliveredBy known (Http3Engine.earlyOutcome c state accepted) := by
  unfold Http3Engine.earlyOutcome
  repeat' split
  all_goals exact valid

theorem DeliveredBy.earlyRestarted (known : Nat → Nat → Prop) (c : Config) (state : Connection) (epoch : Nat) :
    DeliveredBy known (Http3Engine.earlyRestarted c state epoch) := by
  constructor
  · simp [Http3Engine.earlyRestarted, initial]
  · simp [DiscardedPush, grantedPushes, Http3Engine.earlyRestarted, initial]

theorem DeliveredBy.providerClosed {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config) (cause : Http3Stream.CloseCause) :
    DeliveredBy known (Http3Engine.providerClosed c state cause) := valid

#print axioms DeliveredBy.feedbackOne
#print axioms DeliveredBy.earlyRestarted
#print axioms DeliveredBy.retirePush

end Http3Engine.Refinement
