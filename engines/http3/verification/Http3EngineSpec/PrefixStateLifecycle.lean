import Http3EngineSpec.PrefixState

namespace Http3Engine.Refinement

variable {c : Config}

theorem PrefixState.retireStream {state : Connection} (valid : PrefixState c state)
    (id : Nat) : PrefixState c (Http3Engine.retireStream state id) := by
  intro other row found
  simp only [Http3Engine.retireStream] at found
  split at found
  · cases found
  · exact valid other row found

theorem PrefixState.retirePush {state : Connection} (valid : PrefixState c state)
    (push : Nat) : PrefixState c (Http3Engine.retirePush state push) := valid

theorem PrefixState.afterSendSection {state : Connection} (valid : PrefixState c state)
    (id : Nat) (sec : Section) : PrefixState c (Http3Engine.afterSendSection c state id sec) := by
  unfold Http3Engine.afterSendSection
  split
  · exact valid
  · split <;> exact valid

theorem PrefixState.receiveEncoder {state : Connection} (valid : PrefixState c state)
    (id : Nat) (instruction : EncoderInstr) :
    PrefixState c (Http3Engine.receiveEncoder c state id instruction) := by
  unfold Http3Engine.receiveEncoder
  split
  · exact valid
  · split <;> exact valid

theorem PrefixState.receiveDecoder {state : Connection} (valid : PrefixState c state)
    (id : Nat) (instruction : DecoderInstr) : PrefixState c (Http3Engine.receiveDecoder state id instruction) := by
  unfold Http3Engine.receiveDecoder
  split
  · exact valid
  · split <;> exact valid

theorem PrefixState.flushFeedback {state : Connection} (valid : PrefixState c state) :
    PrefixState c (Http3Engine.flushFeedback state) := by
  unfold Http3Engine.flushFeedback
  split
  · exact valid
  · split
    · dsimp only
      split <;> exact valid
    · exact valid

theorem PrefixState.feedbackOne {state next : Connection} (valid : PrefixState c state)
    (instruction : DecoderInstr) (accepted : Http3Engine.feedbackOne state instruction = some next) :
    PrefixState c next := by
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

theorem PrefixState.requestCritical {state : Connection} (valid : PrefixState c state)
    (kind : Critical) : PrefixState c (Http3Engine.requestCritical state kind) := valid

theorem PrefixState.requestStartup {state : Connection} (valid : PrefixState c state) :
    PrefixState c (Http3Engine.requestStartup state) := by
  unfold Http3Engine.requestStartup
  split
  · exact valid
  · split <;> exact valid

theorem PrefixState.startup {state : Connection} (valid : PrefixState c state)
    (kind : Critical) (id : Nat) : PrefixState c (Http3Engine.startup c state kind id) := by
  cases kind <;> unfold Http3Engine.startup <;>
    apply PrefixState.putStream valid <;>
    exact PrefixRow.closed _ _ _ rfl

theorem PrefixState.startupFailed {state : Connection} (valid : PrefixState c state)
    (reason : Http3Stream.OpenFailure) : PrefixState c (Http3Engine.startupFailed state reason) := by
  cases reason <;> exact valid

theorem PrefixState.allocate {state : Connection} (valid : PrefixState c state)
    (direction : Http3Stream.Direction) : PrefixState c (Http3Engine.allocate state direction) := by
  cases direction <;> exact valid

theorem PrefixState.allocationComplete {state : Connection} (valid : PrefixState c state)
    (request : Http3Stream.OpenRequest) (id : Nat) : PrefixState c (Http3Engine.allocationComplete state request id) := by
  unfold Http3Engine.allocationComplete
  cases request.direction <;> exact valid

theorem PrefixState.allocationFailed {state : Connection} (valid : PrefixState c state)
    (request : Http3Stream.OpenRequest) (reason : Http3Stream.OpenFailure) :
    PrefixState c (Http3Engine.allocationFailed state request reason) := by
  unfold Http3Engine.allocationFailed
  cases request.direction <;> exact valid

theorem PrefixState.abandonAllocation {state : Connection} (valid : PrefixState c state)
    (direction : Http3Stream.Direction) (id : Nat) : PrefixState c (Http3Engine.abandonAllocation state direction id) := by
  cases direction <;> exact valid

theorem PrefixState.earlyOutcome {state : Connection} (valid : PrefixState c state)
    (accepted : Bool) : PrefixState c (Http3Engine.earlyOutcome c state accepted) := by
  unfold Http3Engine.earlyOutcome
  split
  · exact valid
  · split <;> exact valid

theorem PrefixState.earlyRestarted (state : Connection) (epoch : Nat) :
    PrefixState c (Http3Engine.earlyRestarted c state epoch) :=
  initial_prefix_state { state.negotiated with earlyAttempted := false, earlyAccepted := false }

theorem PrefixState.providerClosed {state : Connection} (valid : PrefixState c state)
    (cause : Http3Stream.CloseCause) : PrefixState c (Http3Engine.providerClosed c state cause) := valid

theorem PrefixState.peerOpen {state : Connection} (valid : PrefixState c state)
    (id : Nat) : PrefixState c (Http3Engine.peerOpen c state id) := by
  classical
  unfold Http3Engine.peerOpen
  generalize (if c.role = .client then 0 else 1) = initiator
  split
  · exact valid
  · split
    · exact valid
    · split
      · split
        · apply PrefixState.cancelStream
          apply valid.putStream
          simp [PrefixRow]
        · apply valid.putStream
          simp [PrefixRow]
      · apply valid.putStream
        simp [PrefixRow]

theorem PrefixState.peerPrefix {state : Connection} (valid : PrefixState c state)
    (id kind : Nat) (stopUnknown : Bool) :
    PrefixState c (Http3Engine.peerPrefix c state id kind stopUnknown) := by
  classical
  unfold Http3Engine.peerPrefix
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · split
      · split
        · exact valid
        · rename_i empty
          have updated := valid.controlPointer id (Classical.not_not.mp empty)
          apply updated.putStream
          exact valid id row found
      · split
        · exact valid
        · apply valid.putStream
          exact valid id row found
      · split
        · exact valid
        · rename_i empty
          have updated := valid.encoderPointer id (Classical.not_not.mp empty)
          apply updated.putStream
          exact valid id row found
      · split
        · exact valid
        · rename_i empty
          have updated := valid.decoderPointer id (Classical.not_not.mp empty)
          apply updated.putStream
          exact valid id row found
      · apply valid.putStream
        exact valid id row found

theorem PrefixState.peerPushId {state : Connection} (valid : PrefixState c state)
    (id push : Nat) : PrefixState c (Http3Engine.peerPushId c state id push) := by
  classical
  unfold Http3Engine.peerPushId
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · split
      · exact valid
      · dsimp only
        split
        · exact valid
        · split
          · apply PrefixState.cancelStream
            apply PrefixState.putStream
            · exact valid
            · exact valid id row found
          · apply PrefixState.putStream
            · exact valid
            · exact valid id row found

#print axioms PrefixState.startup
#print axioms PrefixState.peerPrefix
#print axioms PrefixState.peerPushId

end Http3Engine.Refinement
