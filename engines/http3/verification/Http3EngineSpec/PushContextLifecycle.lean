import Http3EngineSpec.PushContextUpdates

namespace Http3Engine.Refinement

theorem PushContext.retireStream {c : Config} {state : Connection} (valid : PushContext c state)
    (id : Nat) : PushContext c (Http3Engine.retireStream state id) := by
  constructor
  · intro sid row found
    simp only [Http3Engine.retireStream] at found
    split at found
    · cases found
    · exact valid.row found
  · intro client push promise found sid linked
    have reference := valid.reference client found linked
    refine ⟨reference.1, ?_⟩
    intro row located
    simp only [Http3Engine.retireStream] at located
    split at located
    · cases located
    · exact reference.2 row located

theorem PushContext.retirePush {c : Config} {state : Connection} (valid : PushContext c state)
    (push : Nat) (retirable : PushRetirable c state push) :
    PushContext c (Http3Engine.retirePush state push) := by
  constructor
  · intro id row located
    have rowValid := valid.row located
    refine ⟨rowValid.1, ?_, rowValid.2.2⟩
    intro client other kind
    obtain ⟨promise, found, linked, fields⟩ := rowValid.2.1 client other kind
    by_cases equal : other = push
    · subst other
      obtain ⟨previous, pFound, consumed, _⟩ := retirable
      rw [pFound] at found
      cases found
      simp only [client, ite_true] at consumed
      obtain ⟨_, sid, stream, absent, _⟩ := consumed
      have same : id = sid := by simpa using linked.symm.trans stream
      change state.streams id = some row at located
      rw [same, absent] at located
      cases located
    · exact ⟨promise, by simpa [Http3Engine.retirePush, equal] using found, linked, fields⟩
  · intro client other promise found id linked
    simp only [Http3Engine.retirePush] at found
    split at found
    · cases found
    · exact valid.reference client found linked

theorem PushContext.afterSendSection {c : Config} {state : Connection} (valid : PushContext c state)
    (id : Nat) (sec : Section) : PushContext c (Http3Engine.afterSendSection c state id sec) := by
  unfold Http3Engine.afterSendSection
  split
  · exact valid
  · split <;> exact valid

theorem PushContext.receiveEncoder {c : Config} {state : Connection} (valid : PushContext c state)
    (id : Nat) (instruction : EncoderInstr) :
    PushContext c (Http3Engine.receiveEncoder c state id instruction) := by
  unfold Http3Engine.receiveEncoder
  split
  · exact valid
  · split <;> exact valid

theorem PushContext.receiveDecoder {c : Config} {state : Connection} (valid : PushContext c state)
    (id : Nat) (instruction : DecoderInstr) :
    PushContext c (Http3Engine.receiveDecoder state id instruction) := by
  unfold Http3Engine.receiveDecoder
  split
  · exact valid
  · split <;> exact valid

theorem PushContext.flushFeedback {c : Config} {state : Connection} (valid : PushContext c state) :
    PushContext c (Http3Engine.flushFeedback state) := by
  unfold Http3Engine.flushFeedback
  split
  · exact valid
  · split
    · dsimp only
      split <;> exact valid
    · exact valid

theorem PushContext.feedbackOne {c : Config} {state next : Connection} (valid : PushContext c state)
    (instruction : DecoderInstr) (accepted : Http3Engine.feedbackOne state instruction = some next) :
    PushContext c next := by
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

theorem PushContext.requestCritical {c : Config} {state : Connection} (valid : PushContext c state)
    (kind : Critical) : PushContext c (Http3Engine.requestCritical state kind) := valid

theorem PushContext.requestStartup {c : Config} {state : Connection} (valid : PushContext c state) :
    PushContext c (Http3Engine.requestStartup state) := by
  unfold Http3Engine.requestStartup
  split
  · exact valid
  · split <;> exact valid

theorem PushContext.startup {c : Config} {state : Connection} (valid : PushContext c state)
    (kind : Critical) (id : Nat) (fresh : FreshUni c state id) :
    PushContext c (Http3Engine.startup c state kind id) := by
  have unused : c.role = .client → ProviderNoRetainedAlias state id := by
    intro client
    apply valid.noAlias client
    have value := fresh.2.2.2
    simp only [client, ite_true] at value
    omega
  cases kind with
  | control =>
    exact valid.putOther id { kind := .control, isLocal := true, receivingOpen := false, settingsSeen := true }
      (by intro push; simp) (by simp) unused
  | encoder =>
    exact valid.putOther id { kind := .encoder, isLocal := true, receivingOpen := false }
      (by intro push; simp) (by simp) unused
  | decoder =>
    exact valid.putOther id { kind := .decoder, isLocal := true, receivingOpen := false }
      (by intro push; simp) (by simp) unused

theorem PushContext.startupFailed {c : Config} {state : Connection} (valid : PushContext c state)
    (reason : Http3Stream.OpenFailure) : PushContext c (Http3Engine.startupFailed state reason) := by
  cases reason <;> exact valid

theorem PushContext.allocate {c : Config} {state : Connection} (valid : PushContext c state)
    (direction : Http3Stream.Direction) : PushContext c (Http3Engine.allocate state direction) := by
  cases direction <;> exact valid

theorem PushContext.allocationComplete {c : Config} {state : Connection} (valid : PushContext c state)
    (request : Http3Stream.OpenRequest) (id : Nat) :
    PushContext c (Http3Engine.allocationComplete state request id) := by
  unfold Http3Engine.allocationComplete
  cases request.direction <;> exact valid

theorem PushContext.allocationFailed {c : Config} {state : Connection} (valid : PushContext c state)
    (request : Http3Stream.OpenRequest) (reason : Http3Stream.OpenFailure) :
    PushContext c (Http3Engine.allocationFailed state request reason) := by
  unfold Http3Engine.allocationFailed
  cases request.direction <;> exact valid

theorem PushContext.abandonAllocation {c : Config} {state : Connection} (valid : PushContext c state)
    (direction : Http3Stream.Direction) (id : Nat) :
    PushContext c (Http3Engine.abandonAllocation state direction id) := by cases direction <;> exact valid

theorem PushContext.earlyOutcome {c : Config} {state : Connection} (valid : PushContext c state)
    (accepted : Bool) : PushContext c (Http3Engine.earlyOutcome c state accepted) := by
  unfold Http3Engine.earlyOutcome
  repeat' split
  all_goals exact valid

theorem PushContext.earlyRestarted (c : Config) (state : Connection) (epoch : Nat) :
    PushContext c (Http3Engine.earlyRestarted c state epoch) := by
  simp [PushContext, Http3Engine.earlyRestarted, initial]

theorem PushContext.providerClosed {c : Config} {state : Connection} (valid : PushContext c state)
    (cause : Http3Stream.CloseCause) : PushContext c (Http3Engine.providerClosed c state cause) := valid

#print axioms PushContext.retirePush
#print axioms PushContext.startup
#print axioms PushContext.feedbackOne

end Http3Engine.Refinement
