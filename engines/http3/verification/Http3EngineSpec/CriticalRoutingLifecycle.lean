import Http3EngineSpec.CriticalRouting

namespace Http3Engine.Refinement

theorem CriticalRouting.retireStream {state : Connection} (valid : CriticalRouting state)
    (id : Nat) : CriticalRouting (Http3Engine.retireStream state id) := by
  intro other row found
  simp only [Http3Engine.retireStream] at found
  split at found
  · cases found
  · exact valid other row found

theorem CriticalRouting.retirePush {state : Connection} (valid : CriticalRouting state)
    (push : Nat) : CriticalRouting (Http3Engine.retirePush state push) := valid

theorem CriticalRouting.afterSendSection {state : Connection} (valid : CriticalRouting state)
    (c : Config) (id : Nat) (sec : Section) : CriticalRouting (Http3Engine.afterSendSection c state id sec) := by
  unfold Http3Engine.afterSendSection
  split
  · exact valid
  · split <;> exact valid

theorem CriticalRouting.receiveEncoder {state : Connection} (valid : CriticalRouting state)
    (c : Config) (id : Nat) (instruction : EncoderInstr) :
    CriticalRouting (Http3Engine.receiveEncoder c state id instruction) := by
  unfold Http3Engine.receiveEncoder
  split
  · exact valid
  · split <;> exact valid

theorem CriticalRouting.receiveDecoder {state : Connection} (valid : CriticalRouting state)
    (id : Nat) (instruction : DecoderInstr) : CriticalRouting (Http3Engine.receiveDecoder state id instruction) := by
  unfold Http3Engine.receiveDecoder
  split
  · exact valid
  · split <;> exact valid

theorem CriticalRouting.flushFeedback {state : Connection} (valid : CriticalRouting state) :
    CriticalRouting (Http3Engine.flushFeedback state) := by
  unfold Http3Engine.flushFeedback
  split
  · exact valid
  · split
    · dsimp only
      split <;> exact valid
    · exact valid

theorem CriticalRouting.feedbackOne {state next : Connection} (valid : CriticalRouting state)
    (instruction : DecoderInstr) (accepted : Http3Engine.feedbackOne state instruction = some next) :
    CriticalRouting next := by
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

theorem CriticalRouting.requestCritical {state : Connection} (valid : CriticalRouting state)
    (kind : Critical) : CriticalRouting (Http3Engine.requestCritical state kind) := valid

theorem CriticalRouting.requestStartup {state : Connection} (valid : CriticalRouting state) :
    CriticalRouting (Http3Engine.requestStartup state) := by
  unfold Http3Engine.requestStartup
  split
  · exact valid
  · split <;> exact valid

theorem CriticalRouting.startup {state : Connection} (valid : CriticalRouting state)
    (c : Config) (kind : Critical) (id : Nat) : CriticalRouting (Http3Engine.startup c state kind id) := by
  cases kind <;> unfold Http3Engine.startup <;>
    apply CriticalRouting.putStream valid <;>
    exact CriticalRow.closed _ _ _ rfl

theorem CriticalRouting.startupFailed {state : Connection} (valid : CriticalRouting state)
    (reason : Http3Stream.OpenFailure) : CriticalRouting (Http3Engine.startupFailed state reason) := by
  cases reason <;> exact valid

theorem CriticalRouting.allocate {state : Connection} (valid : CriticalRouting state)
    (direction : Http3Stream.Direction) : CriticalRouting (Http3Engine.allocate state direction) := by
  cases direction <;> exact valid

theorem CriticalRouting.allocationComplete {state : Connection} (valid : CriticalRouting state)
    (request : Http3Stream.OpenRequest) (id : Nat) : CriticalRouting (Http3Engine.allocationComplete state request id) := by
  unfold Http3Engine.allocationComplete
  cases request.direction <;> exact valid

theorem CriticalRouting.allocationFailed {state : Connection} (valid : CriticalRouting state)
    (request : Http3Stream.OpenRequest) (reason : Http3Stream.OpenFailure) :
    CriticalRouting (Http3Engine.allocationFailed state request reason) := by
  unfold Http3Engine.allocationFailed
  cases request.direction <;> exact valid

theorem CriticalRouting.abandonAllocation {state : Connection} (valid : CriticalRouting state)
    (direction : Http3Stream.Direction) (id : Nat) : CriticalRouting (Http3Engine.abandonAllocation state direction id) := by
  cases direction <;> exact valid

theorem CriticalRouting.earlyOutcome {state : Connection} (valid : CriticalRouting state)
    (c : Config) (accepted : Bool) : CriticalRouting (Http3Engine.earlyOutcome c state accepted) := by
  unfold Http3Engine.earlyOutcome
  split
  · exact valid
  · split <;> exact valid

theorem CriticalRouting.earlyRestarted (c : Config) (state : Connection) (epoch : Nat) :
    CriticalRouting (Http3Engine.earlyRestarted c state epoch) :=
  initial_critical_routing c { state.negotiated with earlyAttempted := false, earlyAccepted := false }

theorem CriticalRouting.providerClosed {state : Connection} (valid : CriticalRouting state)
    (c : Config) (cause : Http3Stream.CloseCause) : CriticalRouting (Http3Engine.providerClosed c state cause) := valid

theorem CriticalRouting.peerOpen {state : Connection} (valid : CriticalRouting state)
    (c : Config) (id : Nat) : CriticalRouting (Http3Engine.peerOpen c state id) := by
  classical
  unfold Http3Engine.peerOpen
  generalize (if c.role = .client then 0 else 1) = initiator
  split
  · exact valid
  · split
    · exact valid
    · split
      · split
        · apply CriticalRouting.cancelStream
          apply valid.putStream
          simp [CriticalRow]
        · apply valid.putStream
          simp [CriticalRow]
      · apply valid.putStream
        simp [CriticalRow]

theorem CriticalRouting.peerPrefix {state : Connection} (valid : CriticalRouting state)
    (c : Config) (id kind : Nat) (stopUnknown : Bool) :
    CriticalRouting (Http3Engine.peerPrefix c state id kind stopUnknown) := by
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
          simp [CriticalRow]
      · split
        · exact valid
        · apply valid.putStream
          simp [CriticalRow]
      · split
        · exact valid
        · rename_i empty
          have updated := valid.encoderPointer id (Classical.not_not.mp empty)
          apply updated.putStream
          simp [CriticalRow]
      · split
        · exact valid
        · rename_i empty
          have updated := valid.decoderPointer id (Classical.not_not.mp empty)
          apply updated.putStream
          simp [CriticalRow]
      · apply valid.putStream
        simp [CriticalRow]

theorem CriticalRouting.peerPushId {state : Connection} (valid : CriticalRouting state)
    (c : Config) (id push : Nat) : CriticalRouting (Http3Engine.peerPushId c state id push) := by
  classical
  unfold Http3Engine.peerPushId
  split
  · exact valid
  · split
    · exact valid
    · split
      · exact valid
      · dsimp only
        split
        · exact valid
        · split
          · apply CriticalRouting.cancelStream
            apply CriticalRouting.putStream
            · exact valid
            · simp [CriticalRow]
          · apply CriticalRouting.putStream
            · exact valid
            · simp [CriticalRow]

#print axioms CriticalRouting.startup
#print axioms CriticalRouting.peerPrefix
#print axioms CriticalRouting.peerPushId

end Http3Engine.Refinement
