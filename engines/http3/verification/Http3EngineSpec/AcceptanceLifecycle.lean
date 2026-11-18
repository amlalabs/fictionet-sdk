import Http3EngineSpec.AcceptanceFloor

namespace Http3Engine.Refinement

theorem AcceptanceState.retireStream {floor : Nat} {state : Connection}
    (valid : AcceptanceState floor state) (id : Nat) :
    AcceptanceState floor (Http3Engine.retireStream state id) := valid

theorem AcceptanceState.retirePush {floor : Nat} {state : Connection}
    (valid : AcceptanceState floor state) (push : Nat) :
    AcceptanceState floor (Http3Engine.retirePush state push) := valid

theorem AcceptanceState.afterSendSection {floor : Nat} {state : Connection}
    (valid : AcceptanceState floor state) (c : Config) (id : Nat) (sec : Section) :
    AcceptanceState floor (Http3Engine.afterSendSection c state id sec) := by
  unfold Http3Engine.afterSendSection
  split
  · exact valid
  · split <;> exact valid

theorem AcceptanceState.receiveEncoder {floor : Nat} {state : Connection}
    (valid : AcceptanceState floor state) (c : Config) (id : Nat) (instruction : EncoderInstr) :
    AcceptanceState floor (Http3Engine.receiveEncoder c state id instruction) := by
  unfold Http3Engine.receiveEncoder
  split
  · exact valid.connectionError _
  · split
    · exact valid.connectionError _
    · exact valid

theorem AcceptanceState.receiveDecoder {floor : Nat} {state : Connection}
    (valid : AcceptanceState floor state) (id : Nat) (instruction : DecoderInstr) :
    AcceptanceState floor (Http3Engine.receiveDecoder state id instruction) := by
  unfold Http3Engine.receiveDecoder
  split
  · exact valid.connectionError _
  · split
    · exact valid.connectionError _
    · exact valid

theorem AcceptanceState.flushFeedback {floor : Nat} {state : Connection}
    (valid : AcceptanceState floor state) : AcceptanceState floor (Http3Engine.flushFeedback state) := by
  unfold Http3Engine.flushFeedback
  split
  · exact valid
  · split
    · dsimp only
      split
      · exact valid
      · apply AcceptanceState.emit; exact valid
    · apply AcceptanceState.emit; exact valid

theorem AcceptanceState.feedbackOne {floor : Nat} {state next : Connection}
    (valid : AcceptanceState floor state) (instruction : DecoderInstr)
    (accepted : Http3Engine.feedbackOne state instruction = some next) : AcceptanceState floor next := by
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
      · cases accepted
        apply AcceptanceState.emit
        exact valid
    all_goals
      simp only [Option.bind] at accepted
      split at accepted
      · cases accepted
      · rename_i item found
        rcases item with ⟨owed, required⟩
        simp only at accepted
        split at accepted
        · cases accepted
        · cases accepted
          apply AcceptanceState.emit
          exact valid

theorem AcceptanceState.requestStartup {floor : Nat} {state : Connection}
    (valid : AcceptanceState floor state) : AcceptanceState floor (Http3Engine.requestStartup state) := by
  unfold Http3Engine.requestStartup
  split
  · exact valid
  · split <;> exact valid

theorem AcceptanceState.requestCritical {floor : Nat} {state : Connection}
    (valid : AcceptanceState floor state) (kind : Critical) :
    AcceptanceState floor (Http3Engine.requestCritical state kind) := valid

theorem AcceptanceState.startup {floor : Nat} {state : Connection}
    (valid : AcceptanceState floor state) (c : Config) (kind : Critical) (id : Nat) :
    AcceptanceState floor (Http3Engine.startup c state kind id) := by
  cases kind with
  | control => exact valid
  | encoder | decoder => apply AcceptanceState.emit; exact valid

theorem AcceptanceState.startupFailed {floor : Nat} {state : Connection}
    (valid : AcceptanceState floor state) (reason : Http3Stream.OpenFailure) :
    AcceptanceState floor (Http3Engine.startupFailed state reason) := by
  cases reason with
  | exhausted => apply AcceptanceState.connectionError; exact valid
  | closed => apply AcceptanceState.emit; exact valid

theorem AcceptanceState.allocate {floor : Nat} {state : Connection}
    (valid : AcceptanceState floor state) (direction : Http3Stream.Direction) :
    AcceptanceState floor (Http3Engine.allocate state direction) := by
  cases direction <;> apply AcceptanceState.emit <;> exact valid

theorem AcceptanceState.allocationComplete {floor : Nat} {state : Connection}
    (valid : AcceptanceState floor state) (request : Http3Stream.OpenRequest) (id : Nat) :
    AcceptanceState floor (Http3Engine.allocationComplete state request id) := by
  unfold Http3Engine.allocationComplete
  cases request.direction <;> apply AcceptanceState.emit <;> exact valid

theorem AcceptanceState.allocationFailed {floor : Nat} {state : Connection}
    (valid : AcceptanceState floor state) (request : Http3Stream.OpenRequest) (reason : Http3Stream.OpenFailure) :
    AcceptanceState floor (Http3Engine.allocationFailed state request reason) := by
  unfold Http3Engine.allocationFailed
  cases request.direction <;> apply AcceptanceState.emit <;> exact valid

theorem AcceptanceState.abandonAllocation {floor : Nat} {state : Connection}
    (valid : AcceptanceState floor state) (direction : Http3Stream.Direction) (id : Nat) :
    AcceptanceState floor (Http3Engine.abandonAllocation state direction id) := by
  cases direction <;> apply AcceptanceState.emit <;> exact valid

theorem AcceptanceState.appendQuiet {floor : Nat} {state next : Connection}
    (valid : AcceptanceState floor state) (upper : List Upper)
    (same : next.goawayFloor = state.goawayFloor) (queue : next.upper = state.upper ++ upper)
    (quiet : ∀ out ∈ upper, ∀ id, ¬ AcceptedNotification out id) : AcceptanceState floor next := by
  refine ⟨same ▸ valid.lower, ?_⟩
  intro out member id accepted
  rw [queue] at member
  rcases List.mem_append.mp member with old | fresh
  · exact same ▸ valid.queued out old id accepted
  · exact False.elim (quiet out fresh id accepted)

theorem AcceptanceState.earlyOutcome {floor : Nat} {state : Connection}
    (valid : AcceptanceState floor state) (c : Config) (accepted : Bool) :
    AcceptanceState floor (Http3Engine.earlyOutcome c state accepted) := by
  unfold Http3Engine.earlyOutcome
  split
  · exact valid
  · split
    · apply valid.appendQuiet [.closed .localExhaustion]
      · rfl
      · rfl
      · intro out member id notification
        simp only [List.mem_singleton] at member
        subst out
        cases notification
    · exact valid

theorem AcceptanceState.earlyRestarted {floor : Nat} {state : Connection}
    (valid : AcceptanceState floor state) (c : Config) (epoch : Nat) :
    AcceptanceState floor (Http3Engine.earlyRestarted c state epoch) := by
  apply valid.appendQuiet _
  · rfl
  · rfl
  · intro out member id notification
    obtain ⟨sid, _, selected⟩ := List.mem_filterMap.mp member
    split at selected
    · split at selected
      · cases selected; cases notification
      · cases selected
    · cases selected

theorem AcceptanceState.providerClosed {floor : Nat} {state : Connection}
    (valid : AcceptanceState floor state) (c : Config) (cause : Http3Stream.CloseCause) :
    AcceptanceState floor (Http3Engine.providerClosed c state cause) := by
  apply AcceptanceState.emit
  exact valid

#print axioms AcceptanceState.feedbackOne
#print axioms AcceptanceState.earlyRestarted
#print axioms AcceptanceState.retireStream
#print axioms AcceptanceState.retirePush

end Http3Engine.Refinement
