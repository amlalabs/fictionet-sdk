import Http3EngineSpec.ReceiveWindowControl

namespace Http3Engine.Refinement

theorem ReceiveWindow.retireStream {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (id : Nat) :
    ReceiveWindow c (Http3Engine.retireStream state id) := by
  intro other row found
  simp only [Http3Engine.retireStream] at found
  split at found
  · cases found
  · exact valid other row found

theorem ReceiveWindow.retirePush {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (push : Nat) :
    ReceiveWindow c (Http3Engine.retirePush state push) := by
  intro id row found opened
  have facts := valid id row found opened
  refine ⟨facts.1, ?_⟩
  intro client other kind
  have old := facts.2 client other kind
  refine ⟨old.1, ?_⟩
  intro promise present
  simp only [Http3Engine.retirePush] at present
  split at present
  · cases present
  · exact old.2 promise present

theorem ReceiveWindow.afterSendSection {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (id : Nat) (sec : Section) :
    ReceiveWindow c (Http3Engine.afterSendSection c state id sec) := by
  unfold Http3Engine.afterSendSection
  split
  · exact valid
  · split <;> exact valid

theorem ReceiveWindow.receiveEncoder {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (id : Nat) (instruction : EncoderInstr) :
    ReceiveWindow c (Http3Engine.receiveEncoder c state id instruction) := by
  unfold Http3Engine.receiveEncoder
  split
  · exact valid
  · split <;> exact valid

theorem ReceiveWindow.receiveDecoder {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (id : Nat) (instruction : DecoderInstr) :
    ReceiveWindow c (Http3Engine.receiveDecoder state id instruction) := by
  unfold Http3Engine.receiveDecoder
  split
  · exact valid
  · split <;> exact valid

theorem ReceiveWindow.flushFeedback {c : Config} {state : Connection} (valid : ReceiveWindow c state) :
    ReceiveWindow c (Http3Engine.flushFeedback state) := by
  unfold Http3Engine.flushFeedback
  split
  · exact valid
  · split
    · dsimp only
      split <;> exact valid
    · exact valid

theorem ReceiveWindow.feedbackOne {c : Config} {state next : Connection}
    (valid : ReceiveWindow c state) (instruction : DecoderInstr)
    (accepted : Http3Engine.feedbackOne state instruction = some next) : ReceiveWindow c next := by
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

theorem ReceiveWindow.requestStartup {c : Config} {state : Connection} (valid : ReceiveWindow c state) :
    ReceiveWindow c (Http3Engine.requestStartup state) := by
  unfold Http3Engine.requestStartup
  repeat' split
  all_goals exact valid

theorem ReceiveWindow.startup {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (kind : Critical) (id : Nat) :
    ReceiveWindow c (Http3Engine.startup c state kind id) := by
  cases kind with
  | control =>
    exact valid.putStream id { kind := .control, isLocal := true, receivingOpen := false, settingsSeen := true }
      (WindowRow.closed c _ _ id _ rfl)
  | encoder =>
    exact valid.putStream id { kind := .encoder, isLocal := true, receivingOpen := false }
      (WindowRow.closed c _ _ id _ rfl)
  | decoder =>
    exact valid.putStream id { kind := .decoder, isLocal := true, receivingOpen := false }
      (WindowRow.closed c _ _ id _ rfl)

theorem ReceiveWindow.startupFailed {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (reason : Http3Stream.OpenFailure) :
    ReceiveWindow c (Http3Engine.startupFailed state reason) := by
  cases reason <;> exact valid

theorem ReceiveWindow.allocate {c : Config} {state : Connection} (valid : ReceiveWindow c state)
    (direction : Http3Stream.Direction) : ReceiveWindow c (Http3Engine.allocate state direction) := by
  cases direction <;> exact valid

theorem ReceiveWindow.allocationComplete {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (request : Http3Stream.OpenRequest) (id : Nat) :
    ReceiveWindow c (Http3Engine.allocationComplete state request id) := by
  unfold Http3Engine.allocationComplete
  cases request.direction <;> exact valid

theorem ReceiveWindow.allocationFailed {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (request : Http3Stream.OpenRequest) (reason : Http3Stream.OpenFailure) :
    ReceiveWindow c (Http3Engine.allocationFailed state request reason) := by
  unfold Http3Engine.allocationFailed
  cases request.direction <;> exact valid

theorem ReceiveWindow.abandonAllocation {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (direction : Http3Stream.Direction) (id : Nat) :
    ReceiveWindow c (Http3Engine.abandonAllocation state direction id) := by
  cases direction <;> exact valid

theorem ReceiveWindow.earlyOutcome {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (accepted : Bool) : ReceiveWindow c (Http3Engine.earlyOutcome c state accepted) := by
  unfold Http3Engine.earlyOutcome
  repeat' split
  all_goals exact valid

theorem ReceiveWindow.earlyRestarted (c : Config) (state : Connection) (epoch : Nat) :
    ReceiveWindow c (Http3Engine.earlyRestarted c state epoch) := by
  simp [ReceiveWindow, Http3Engine.earlyRestarted, initial]

#print axioms ReceiveWindow.retirePush
#print axioms ReceiveWindow.startup
#print axioms ReceiveWindow.earlyRestarted

end Http3Engine.Refinement
