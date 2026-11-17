import Http3EngineSpec.CompletedClosed

namespace Http3Engine.Refinement

theorem CompletedClosed.retireStream {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (id : Nat) : CompletedClosed c (Http3Engine.retireStream state id) := by
  intro client push previous found delivered
  obtain ⟨sid, linked, quiet⟩ := valid client push previous found delivered
  refine ⟨sid, linked, ?_⟩
  intro row present
  simp only [Http3Engine.retireStream] at present
  split at present
  · cases present
  · exact quiet row present

theorem CompletedClosed.retirePush {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (push : Nat) : CompletedClosed c (Http3Engine.retirePush state push) := by
  intro client other previous found delivered
  simp only [Http3Engine.retirePush] at found
  split at found
  · cases found
  · exact valid client other previous found delivered

theorem CompletedClosed.afterSendSection {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (id : Nat) (sec : Section) : CompletedClosed c (Http3Engine.afterSendSection c state id sec) := by
  unfold Http3Engine.afterSendSection
  split
  · exact valid
  · split <;> exact valid

theorem CompletedClosed.receiveEncoder {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (id : Nat) (instruction : EncoderInstr) : CompletedClosed c (Http3Engine.receiveEncoder c state id instruction) := by
  unfold Http3Engine.receiveEncoder
  split
  · exact valid
  · split <;> exact valid

theorem CompletedClosed.receiveDecoder {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (id : Nat) (instruction : DecoderInstr) : CompletedClosed c (Http3Engine.receiveDecoder state id instruction) := by
  unfold Http3Engine.receiveDecoder
  split
  · exact valid
  · split <;> exact valid

theorem CompletedClosed.flushFeedback {c : Config} {state : Connection} (valid : CompletedClosed c state) :
    CompletedClosed c (Http3Engine.flushFeedback state) := by
  unfold Http3Engine.flushFeedback
  split
  · exact valid
  · split
    · dsimp only
      split <;> exact valid
    · exact valid

theorem CompletedClosed.feedbackOne {c : Config} {state next : Connection} (valid : CompletedClosed c state)
    (instruction : DecoderInstr) (accepted : Http3Engine.feedbackOne state instruction = some next) :
    CompletedClosed c next := by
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

theorem CompletedClosed.requestStartup {c : Config} {state : Connection} (valid : CompletedClosed c state) :
    CompletedClosed c (Http3Engine.requestStartup state) := by
  unfold Http3Engine.requestStartup
  split
  · exact valid
  · split <;> exact valid

theorem CompletedClosed.startup {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (kind : Critical) (id : Nat) : CompletedClosed c (Http3Engine.startup c state kind id) := by
  cases kind <;> exact valid.putStreamClosed id _ rfl

theorem CompletedClosed.startupFailed {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (reason : Http3Stream.OpenFailure) : CompletedClosed c (Http3Engine.startupFailed state reason) := by
  cases reason <;> exact valid

theorem CompletedClosed.allocate {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (direction : Http3Stream.Direction) : CompletedClosed c (Http3Engine.allocate state direction) := by
  cases direction <;> exact valid

theorem CompletedClosed.allocationComplete {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (request : Http3Stream.OpenRequest) (id : Nat) : CompletedClosed c (Http3Engine.allocationComplete state request id) := by
  unfold Http3Engine.allocationComplete
  cases request.direction <;> exact valid

theorem CompletedClosed.allocationFailed {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (request : Http3Stream.OpenRequest) (reason : Http3Stream.OpenFailure) :
    CompletedClosed c (Http3Engine.allocationFailed state request reason) := by
  unfold Http3Engine.allocationFailed
  cases request.direction <;> exact valid

theorem CompletedClosed.abandonAllocation {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (direction : Http3Stream.Direction) (id : Nat) : CompletedClosed c (Http3Engine.abandonAllocation state direction id) := by
  cases direction <;> exact valid

theorem CompletedClosed.earlyOutcome {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (accepted : Bool) : CompletedClosed c (Http3Engine.earlyOutcome c state accepted) := by
  unfold Http3Engine.earlyOutcome
  repeat' split
  all_goals exact valid

theorem CompletedClosed.earlyRestarted (c : Config) (state : Connection) (epoch : Nat) :
    CompletedClosed c (Http3Engine.earlyRestarted c state epoch) := by simp [CompletedClosed, Http3Engine.earlyRestarted, initial]

#print axioms CompletedClosed.retireStream
#print axioms CompletedClosed.startup
#print axioms CompletedClosed.feedbackOne

end Http3Engine.Refinement
