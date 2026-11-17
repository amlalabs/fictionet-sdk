import Http3EngineSpec.QueueState

namespace Http3Engine

theorem EncodingState.retireStream {state : Connection} (valid : EncodingState state)
    (id : Nat) : EncodingState (retireStream state id) := by
  refine { valid with streams := ?_, streamCatalog := ?_, streamDistinct := ?_ }
  · intro other row found
    simp only [Http3Engine.retireStream] at found
    split at found
    · cases found
    · exact valid.streams other row found
  · intro other
    by_cases same : other = id
    · subst other
      simp [Http3Engine.retireStream]
    · simp [Http3Engine.retireStream, same, valid.streamCatalog]
  · exact valid.streamDistinct.filter _

theorem EncodingState.retirePush {state : Connection} (valid : EncodingState state)
    (id : Nat) : EncodingState (retirePush state id) := by
  refine { valid with pushes := ?_, pushCatalog := ?_ }
  · intro other row found
    simp only [Http3Engine.retirePush] at found
    split at found
    · cases found
    · exact valid.pushes other row found
  · intro other
    by_cases same : other = id
    · subst other
      simp [Http3Engine.retirePush]
    · simp [Http3Engine.retirePush, same, valid.pushCatalog]

theorem EncodingState.allocate {state : Connection} (valid : EncodingState state)
    (c : Config) (direction : Http3Stream.Direction) (allowed : CanAllocate c state direction) :
    EncodingState (allocate state direction) := by
  cases direction <;> apply EncodingState.emit
  all_goals first
    | exact { valid with }
    | intro maximum _ out member
      simp only [List.mem_singleton] at member
      subst out
      exact ⟨⟨valid.epoch, allowed.2.1⟩, none, rfl⟩

theorem EncodingState.allocationComplete {state : Connection} (valid : EncodingState state)
    (request : Http3Stream.OpenRequest) (id : Nat) (stream : VarInt id) :
    EncodingState (allocationComplete state request id) := by
  unfold Http3Engine.allocationComplete
  cases request.direction <;> apply EncodingState.emitUpper
  · exact { valid with bidi := by intro other same; cases same; exact stream }
  · exact { valid with uni := by intro other same; cases same; exact stream }

theorem EncodingState.allocationFailed {state : Connection} (valid : EncodingState state)
    (request : Http3Stream.OpenRequest) (reason : Http3Stream.OpenFailure) :
    EncodingState (allocationFailed state request reason) := by
  unfold Http3Engine.allocationFailed
  cases request.direction <;> apply EncodingState.emitUpper <;> exact { valid with }

theorem EncodingState.abandonAllocation {state : Connection} (valid : EncodingState state)
    (direction : Http3Stream.Direction) (id : Nat) (allowed : Allocated state direction id) :
    EncodingState (abandonAllocation state direction id) := by
  have stream : VarInt id := by
    cases direction
    · exact valid.bidi id allowed.1
    · exact valid.uni id allowed.1
  cases direction <;> apply EncodingState.emit
  all_goals first
    | exact { valid with bidi := (by first | exact valid.bidi | simp), uni := (by first | exact valid.uni | simp) }
    | intro maximum _ out member
      simp only [List.mem_singleton] at member
      subst out
      exact encodable_reset maximum id .noError stream (by
        unfold VarInt Error.code Http3Spec.H3Error.code; decide)

theorem EncodingState.startupFailed {state : Connection} (valid : EncodingState state)
    (reason : Http3Stream.OpenFailure) : EncodingState (startupFailed state reason) := by
  cases reason with
  | exhausted =>
    exact (show EncodingState { state with opening := none } from { valid with }).connectionError .noError
      (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
  | closed => exact EncodingState.emitUpper (by exact { valid with }) _

theorem EncodingState.earlyOutcome {state : Connection} (valid : EncodingState state)
    (c : Config) (accepted : Bool) : EncodingState (earlyOutcome c state accepted) := by
  unfold Http3Engine.earlyOutcome
  split
  · exact { valid with }
  · split
    · refine { valid with queue := ?_ }
      intro maximum _ out member
      simp only [List.mem_singleton] at member
      subst out
      exact ⟨True.intro, none, rfl⟩
    · rename_i refused
      refine { valid with queue := ?_ }
      intro maximum _ out member
      simp only [List.mem_singleton] at member
      subst out
      exact ⟨⟨by omega, by omega⟩, none, rfl⟩

theorem EncodingState.earlyRestarted (c : Config) (state : Connection) (epoch : Nat)
    (fresh : epoch < Http3Stream.counterBound) : EncodingState (earlyRestarted c state epoch) := by
  have initial := initial_encoding_state c { state.negotiated with earlyAttempted := false, earlyAccepted := false }
  exact { initial with epoch := fresh }

theorem EncodingState.providerClosed {state : Connection} (valid : EncodingState state)
    (c : Config) (cause : Http3Stream.CloseCause) : EncodingState (providerClosed c state cause) := by
  exact EncodingState.emitUpper (by exact { valid with }) _

theorem EncodingState.receiveEncoder {state : Connection} (valid : EncodingState state)
    (c : Config) (id : Nat) (instruction : EncoderInstr) :
    EncodingState (receiveEncoder c state id instruction) := by
  unfold Http3Engine.receiveEncoder
  split
  · exact valid.connectionError .frameUnexpected (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
  · split
    · exact valid.connectionError .encoderStream (by unfold VarInt Error.code; decide)
    · exact { valid with }

theorem applyDecoder_feedback {before after : QpackState} {instruction : DecoderInstr}
    (accepted : applyDecoder before instruction = some after) : after.feedback = before.feedback := by
  cases instruction with
  | sectionAck stream =>
    simp only [applyDecoder] at accepted
    cases found : before.outstanding.find? (fun out => out.stream == stream) with
    | none => simp [found] at accepted
    | some entry => simp [found] at accepted; subst after; rfl
  | streamCancel stream => cases accepted; rfl
  | insertCountIncrement increment =>
    simp only [applyDecoder] at accepted
    split at accepted
    · cases accepted; rfl
    · cases accepted

theorem EncodingState.receiveDecoder {state : Connection} (valid : EncodingState state)
    (id : Nat) (instruction : DecoderInstr) : EncodingState (receiveDecoder state id instruction) := by
  unfold Http3Engine.receiveDecoder
  split
  · exact valid.connectionError .frameUnexpected (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
  · split
    · exact valid.connectionError .decoderStream (by unfold VarInt Error.code; decide)
    · rename_i next accepted
      refine { valid with feedback := ?_ }
      simpa only [FeedbackOperands, applyDecoder_feedback accepted] using valid.feedback

theorem EncodingState.feedbackOne {state next : Connection} (valid : EncodingState state)
    (instruction : DecoderInstr) (accepted : feedbackOne state instruction = some next) :
    EncodingState next := by
  unfold Http3Engine.feedbackOne at accepted
  cases opened : state.localDecoder with
  | none => simp [opened] at accepted
  | some id =>
    have stream := valid.decoder id opened
    simp only [opened, bind, Option.bind_some] at accepted
    cases instruction
    case insertCountIncrement amount =>
      simp only at accepted
      split at accepted
      · cases accepted
      · rename_i positive
        cases accepted
        apply EncodingState.emit
        · exact { valid with decoder := by intro other equal; cases equal; exact stream }
        · intro maximum _ out member
          simp only [List.mem_singleton] at member
          subst out
          exact encodable_decoder maximum id _ stream (by
            simp only [DecoderOperands]
            by_contra zero
            exact positive (Or.inl (by omega)))
    all_goals
      simp only [Option.bind] at accepted
      split at accepted
      · cases accepted
      · rename_i item found
        rcases item with ⟨owed, required⟩
        have operands := valid.feedback (owed, required) (List.mem_of_find?_eq_some found)
        simp only at accepted
        split at accepted
        · cases accepted
        · rename_i same
          have equal := Classical.not_not.mp same
          cases accepted
          apply EncodingState.emit
          · refine { valid with decoder := (by intro other equal; cases equal; exact stream), feedback := ?_ }
            intro item member
            exact valid.feedback item (List.mem_of_mem_erase member)
          · intro maximum _ out member
            simp only [List.mem_singleton] at member
            subst out
            apply encodable_decoder maximum id _ stream
            simpa only [equal] using operands

theorem codecFault_bounded {state : Connection} {id : Nat} {fault : Fault}
    (located : CodecFault state id fault) : VarInt fault.error.code := by
  rcases located with ⟨row, _, (⟨code, _⟩ | ⟨code, _⟩ | ⟨code, _⟩ | ⟨code, _⟩)⟩ <;>
    rw [code] <;> unfold VarInt Error.code Http3Spec.H3Error.code <;> decide

theorem cancelRequest_bounded {c : Config} {row : Stream} {error : Error}
    (allowed : CanCancelRequest c row error) : VarInt error.code := by
  obtain ⟨_, allowed⟩ := allowed
  split at allowed
  · split at allowed
    · subst error; unfold VarInt Error.code Http3Spec.H3Error.code; decide
    · subst error; unfold VarInt Error.code Http3Spec.H3Error.code; decide
  · rcases allowed with rfl | ⟨_, rfl⟩ <;>
      unfold VarInt Error.code Http3Spec.H3Error.code <;> decide

#print axioms EncodingState.earlyRestarted
#print axioms EncodingState.receiveEncoder
#print axioms EncodingState.receiveDecoder
#print axioms EncodingState.feedbackOne

end Http3Engine
