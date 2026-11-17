import Http3EngineSpec.SettingsState

namespace Http3Engine.Refinement

theorem SettingsState.retireStream {c : Config} {state : Connection} (valid : SettingsState c state)
    (id : Nat) : SettingsState c (Http3Engine.retireStream state id) := valid

theorem SettingsState.retirePush {c : Config} {state : Connection} (valid : SettingsState c state)
    (push : Nat) : SettingsState c (Http3Engine.retirePush state push) := valid

theorem SettingsState.afterSendSection {c : Config} {state : Connection} (valid : SettingsState c state)
    (id : Nat) (sec : Section) : SettingsState c (Http3Engine.afterSendSection c state id sec) := by
  unfold Http3Engine.afterSendSection
  split
  · exact valid
  · split <;> exact valid

theorem SettingsState.receiveEncoder {c : Config} {state : Connection} (valid : SettingsState c state)
    (id : Nat) (instruction : EncoderInstr) :
    SettingsState c (Http3Engine.receiveEncoder c state id instruction) := by
  unfold Http3Engine.receiveEncoder
  split
  · exact valid
  · split <;> exact valid

theorem SettingsState.receiveDecoder {c : Config} {state : Connection} (valid : SettingsState c state)
    (id : Nat) (instruction : DecoderInstr) : SettingsState c (Http3Engine.receiveDecoder state id instruction) := by
  unfold Http3Engine.receiveDecoder
  split
  · exact valid
  · split <;> exact valid

theorem SettingsState.flushFeedback {c : Config} {state : Connection} (valid : SettingsState c state) :
    SettingsState c (Http3Engine.flushFeedback state) := by
  unfold Http3Engine.flushFeedback
  split
  · exact valid
  · split
    · dsimp only
      split <;> exact valid
    · exact valid

theorem SettingsState.feedbackOne {c : Config} {state next : Connection} (valid : SettingsState c state)
    (instruction : DecoderInstr) (accepted : Http3Engine.feedbackOne state instruction = some next) :
    SettingsState c next := by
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

theorem SettingsState.requestCritical {c : Config} {state : Connection} (valid : SettingsState c state)
    (kind : Critical) : SettingsState c (Http3Engine.requestCritical state kind) := valid

theorem SettingsState.requestStartup {c : Config} {state : Connection} (valid : SettingsState c state) :
    SettingsState c (Http3Engine.requestStartup state) := by
  unfold Http3Engine.requestStartup
  split
  · exact valid
  · split <;> exact valid

theorem SettingsState.startup {c : Config} {state : Connection} (valid : SettingsState c state)
    (kind : Critical) (id : Nat) : SettingsState c (Http3Engine.startup c state kind id) := by
  cases kind <;> exact valid

theorem SettingsState.startupFailed {c : Config} {state : Connection} (valid : SettingsState c state)
    (reason : Http3Stream.OpenFailure) : SettingsState c (Http3Engine.startupFailed state reason) := by
  cases reason <;> exact valid

theorem SettingsState.allocate {c : Config} {state : Connection} (valid : SettingsState c state)
    (direction : Http3Stream.Direction) : SettingsState c (Http3Engine.allocate state direction) := by
  cases direction <;> exact valid

theorem SettingsState.allocationComplete {c : Config} {state : Connection} (valid : SettingsState c state)
    (request : Http3Stream.OpenRequest) (id : Nat) : SettingsState c (Http3Engine.allocationComplete state request id) := by
  unfold Http3Engine.allocationComplete
  cases request.direction <;> exact valid

theorem SettingsState.allocationFailed {c : Config} {state : Connection} (valid : SettingsState c state)
    (request : Http3Stream.OpenRequest) (reason : Http3Stream.OpenFailure) :
    SettingsState c (Http3Engine.allocationFailed state request reason) := by
  unfold Http3Engine.allocationFailed
  cases request.direction <;> exact valid

theorem SettingsState.abandonAllocation {c : Config} {state : Connection} (valid : SettingsState c state)
    (direction : Http3Stream.Direction) (id : Nat) : SettingsState c (Http3Engine.abandonAllocation state direction id) := by
  cases direction <;> exact valid

theorem SettingsState.earlyOutcome {c : Config} {state : Connection} (valid : SettingsState c state)
    (accepted : Bool) (pending : state.earlyPending = true) :
    SettingsState c (Http3Engine.earlyOutcome c state accepted) := by
  cases accepted with
  | true =>
    refine ⟨valid.beforeSettings, fun _ => valid.pending pending, ?_, valid.rememberedTable⟩
    intro impossible
    cases impossible
  | false =>
    unfold Http3Engine.earlyOutcome
    simp only [Bool.false_eq_true, ite_false]
    split
    all_goals
      refine ⟨valid.beforeSettings, valid.accepted, ?_, valid.rememberedTable⟩
      intro impossible
      cases impossible

theorem SettingsState.earlyRestarted (c : Config) (state : Connection) (epoch : Nat) :
    SettingsState c (Http3Engine.earlyRestarted c state epoch) := by
  simp [SettingsState, Http3Engine.earlyRestarted, initial]

theorem SettingsState.providerClosed {c : Config} {state : Connection} (valid : SettingsState c state)
    (cause : Http3Stream.CloseCause) : SettingsState c (Http3Engine.providerClosed c state cause) := valid

#print axioms SettingsState.startup
#print axioms SettingsState.feedbackOne
#print axioms SettingsState.earlyOutcome
#print axioms SettingsState.earlyRestarted

end Http3Engine.Refinement
