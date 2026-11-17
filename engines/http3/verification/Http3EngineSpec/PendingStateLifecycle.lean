import Http3EngineSpec.PendingState

namespace Http3Engine.Refinement

variable {c : Config}

theorem PendingState.retireStream {state : Connection} (valid : PendingState state)
    (id : Nat) : PendingState (Http3Engine.retireStream state id) := by
  intro other row found
  simp only [Http3Engine.retireStream] at found
  split at found
  · cases found
  · exact valid other row found

theorem PendingState.retirePush {state : Connection} (valid : PendingState state)
    (push : Nat) : PendingState (Http3Engine.retirePush state push) := valid

theorem PendingState.afterSendSection {state : Connection} (valid : PendingState state)
    (id : Nat) (sec : Section) : PendingState (Http3Engine.afterSendSection c state id sec) := by
  unfold Http3Engine.afterSendSection
  split
  · exact valid
  · split <;> exact valid

theorem PendingState.receiveEncoder {state : Connection} (valid : PendingState state)
    (id : Nat) (instruction : EncoderInstr) :
    PendingState (Http3Engine.receiveEncoder c state id instruction) := by
  unfold Http3Engine.receiveEncoder
  split
  · exact valid
  · split <;> exact valid

theorem PendingState.receiveDecoder {state : Connection} (valid : PendingState state)
    (id : Nat) (instruction : DecoderInstr) : PendingState (Http3Engine.receiveDecoder state id instruction) := by
  unfold Http3Engine.receiveDecoder
  split
  · exact valid
  · split <;> exact valid

theorem PendingState.flushFeedback {state : Connection} (valid : PendingState state) :
    PendingState (Http3Engine.flushFeedback state) := by
  unfold Http3Engine.flushFeedback
  split
  · exact valid
  · split
    · dsimp only
      split <;> exact valid
    · exact valid

theorem PendingState.feedbackOne {state next : Connection} (valid : PendingState state)
    (instruction : DecoderInstr) (accepted : Http3Engine.feedbackOne state instruction = some next) :
    PendingState next := by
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

theorem PendingState.requestCritical {state : Connection} (valid : PendingState state)
    (kind : Critical) : PendingState (Http3Engine.requestCritical state kind) := valid

theorem PendingState.requestStartup {state : Connection} (valid : PendingState state) :
    PendingState (Http3Engine.requestStartup state) := by
  unfold Http3Engine.requestStartup
  split
  · exact valid
  · split <;> exact valid

theorem PendingState.startup {state : Connection} (valid : PendingState state)
    (kind : Critical) (id : Nat) : PendingState (Http3Engine.startup c state kind id) := by
  cases kind <;> unfold Http3Engine.startup <;>
    apply PendingState.putStream valid <;>
    exact PendingRow.empty _ rfl

theorem PendingState.startupFailed {state : Connection} (valid : PendingState state)
    (reason : Http3Stream.OpenFailure) : PendingState (Http3Engine.startupFailed state reason) := by
  cases reason <;> exact valid

theorem PendingState.allocate {state : Connection} (valid : PendingState state)
    (direction : Http3Stream.Direction) : PendingState (Http3Engine.allocate state direction) := by
  cases direction <;> exact valid

theorem PendingState.allocationComplete {state : Connection} (valid : PendingState state)
    (request : Http3Stream.OpenRequest) (id : Nat) : PendingState (Http3Engine.allocationComplete state request id) := by
  unfold Http3Engine.allocationComplete
  cases request.direction <;> exact valid

theorem PendingState.allocationFailed {state : Connection} (valid : PendingState state)
    (request : Http3Stream.OpenRequest) (reason : Http3Stream.OpenFailure) :
    PendingState (Http3Engine.allocationFailed state request reason) := by
  unfold Http3Engine.allocationFailed
  cases request.direction <;> exact valid

theorem PendingState.abandonAllocation {state : Connection} (valid : PendingState state)
    (direction : Http3Stream.Direction) (id : Nat) : PendingState (Http3Engine.abandonAllocation state direction id) := by
  cases direction <;> exact valid

theorem PendingState.earlyOutcome {state : Connection} (valid : PendingState state)
    (accepted : Bool) : PendingState (Http3Engine.earlyOutcome c state accepted) := by
  unfold Http3Engine.earlyOutcome
  split
  · exact valid
  · split <;> exact valid

theorem PendingState.earlyRestarted (state : Connection) (epoch : Nat) :
    PendingState (Http3Engine.earlyRestarted c state epoch) :=
  PendingState.initial c { state.negotiated with earlyAttempted := false, earlyAccepted := false }

theorem PendingState.providerClosed {state : Connection} (valid : PendingState state)
    (cause : Http3Stream.CloseCause) : PendingState (Http3Engine.providerClosed c state cause) := valid

theorem PendingState.peerOpen {state : Connection} (valid : PendingState state)
    (id : Nat) : PendingState (Http3Engine.peerOpen c state id) := by
  classical
  unfold Http3Engine.peerOpen
  generalize (if c.role = .client then 0 else 1) = initiator
  split
  · exact valid
  · split
    · exact valid
    · split
      · split
        · apply PendingState.cancelStream
          apply valid.putStream
          exact PendingRow.empty _ rfl
        · apply valid.putStream
          exact PendingRow.empty _ rfl
      · apply valid.putStream
        exact PendingRow.empty _ rfl

theorem PendingState.peerPrefix {state : Connection} (valid : PendingState state)
    (id kind : Nat) (stopUnknown : Bool) :
    PendingState (Http3Engine.peerPrefix c state id kind stopUnknown) := by
  classical
  unfold Http3Engine.peerPrefix
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · rename_i sourceKind
      have original : row.kind = .prefix := Classical.not_not.mp sourceKind
      have previousEmpty := (valid id row found).nonmessage_empty (by simp [original])
      split
      · split
        · exact valid
        · rename_i empty
          have updated := valid.controlPointer id (Classical.not_not.mp empty)
          apply updated.putStream
          exact PendingRow.empty _ previousEmpty
      · split
        · exact valid
        · apply valid.putStream
          exact PendingRow.empty _ previousEmpty
      · split
        · exact valid
        · rename_i empty
          have updated := valid.encoderPointer id (Classical.not_not.mp empty)
          apply updated.putStream
          exact PendingRow.empty _ previousEmpty
      · split
        · exact valid
        · rename_i empty
          have updated := valid.decoderPointer id (Classical.not_not.mp empty)
          apply updated.putStream
          exact PendingRow.empty _ previousEmpty
      · apply valid.putStream
        exact PendingRow.empty _ previousEmpty

theorem PendingState.peerPushId {state : Connection} (valid : PendingState state)
    (id push : Nat) : PendingState (Http3Engine.peerPushId c state id push) := by
  classical
  unfold Http3Engine.peerPushId
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · rename_i sourceKind
      have original : row.kind = .pushPrefix := by tauto
      have previousEmpty := (valid id row found).nonmessage_empty (by simp [original])
      split
      · exact valid
      · dsimp only
        split
        · exact valid
        · split
          · apply PendingState.cancelStream
            apply PendingState.putStream
            · exact valid
            · exact PendingRow.empty _ previousEmpty
          · apply PendingState.putStream
            · exact valid
            · exact PendingRow.empty _ previousEmpty

#print axioms PendingState.startup
#print axioms PendingState.peerPrefix
#print axioms PendingState.peerPushId

end Http3Engine.Refinement
