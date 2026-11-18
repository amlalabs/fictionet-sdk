import Http3EngineSpec.GrantProjection

namespace Http3Engine.Refinement

@[simp] theorem grants_after_send_section (c : Config) (state : Connection) (id : Nat) (sec : Section) :
    grantView (Http3Engine.afterSendSection c state id sec) = grantView state := by
  unfold Http3Engine.afterSendSection
  repeat' first | rfl | split

@[simp] theorem grants_receive_encoder (c : Config) (state : Connection) (id : Nat) (instruction : EncoderInstr) :
    grantView (Http3Engine.receiveEncoder c state id instruction) = grantView state := by
  unfold Http3Engine.receiveEncoder
  repeat' first | rfl | split

theorem decoder_encoding_unchanged {before after : QpackState} {instruction : DecoderInstr}
    (accepted : Http3Engine.applyDecoder before instruction = some after) : after.encoding = before.encoding := by
  cases instruction with
  | sectionAck stream =>
    simp only [Http3Engine.applyDecoder] at accepted
    cases found : before.outstanding.find? (fun item => item.stream == stream) with
    | none => simp [found] at accepted
    | some item =>
      simp only [found, Option.bind_eq_bind, Option.bind_some, pure, Option.some.injEq] at accepted
      cases accepted
      rfl
  | streamCancel stream =>
    cases accepted
    rfl
  | insertCountIncrement amount =>
    simp only [Http3Engine.applyDecoder] at accepted
    split at accepted
    · cases accepted; rfl
    · cases accepted

@[simp] theorem grants_receive_decoder (state : Connection) (id : Nat) (instruction : DecoderInstr) :
    grantView (Http3Engine.receiveDecoder state id instruction) = grantView state := by
  unfold Http3Engine.receiveDecoder
  split
  · rfl
  · split
    · rfl
    · rename_i next accepted
      exact congrArg (fun table => (((state.sentMaximumPush, state.pushPermissions), state.sentGoaway), table))
        (decoder_encoding_unchanged accepted)

@[simp] theorem grants_flush_feedback (state : Connection) :
    grantView (Http3Engine.flushFeedback state) = grantView state := by
  unfold Http3Engine.flushFeedback
  dsimp only
  repeat' first | rfl | split

theorem grants_feedback_one {state next : Connection} (instruction : DecoderInstr)
    (accepted : Http3Engine.feedbackOne state instruction = some next) : grantView next = grantView state := by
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
      · cases accepted; rfl
    all_goals
      simp only [Option.bind] at accepted
      split at accepted
      · cases accepted
      · rename_i item found
        rcases item with ⟨owed, required⟩
        simp only at accepted
        split at accepted
        · cases accepted
        · cases accepted; rfl

@[simp] theorem grants_request_startup (state : Connection) :
    grantView (Http3Engine.requestStartup state) = grantView state := by
  unfold Http3Engine.requestStartup
  repeat' first | rfl | split

@[simp] theorem grants_startup (c : Config) (state : Connection) (kind : Critical) (id : Nat) :
    grantView (Http3Engine.startup c state kind id) = grantView state := by cases kind <;> rfl

@[simp] theorem grants_startup_failed (state : Connection) (reason : Http3Stream.OpenFailure) :
    grantView (Http3Engine.startupFailed state reason) = grantView state := by cases reason <;> rfl

@[simp] theorem grants_allocate (state : Connection) (direction : Http3Stream.Direction) :
    grantView (Http3Engine.allocate state direction) = grantView state := by cases direction <;> rfl

@[simp] theorem grants_allocation_complete (state : Connection) (request : Http3Stream.OpenRequest) (id : Nat) :
    grantView (Http3Engine.allocationComplete state request id) = grantView state := by
  unfold Http3Engine.allocationComplete
  cases request.direction <;> rfl

@[simp] theorem grants_allocation_failed (state : Connection) (request : Http3Stream.OpenRequest)
    (reason : Http3Stream.OpenFailure) : grantView (Http3Engine.allocationFailed state request reason) = grantView state := by
  unfold Http3Engine.allocationFailed
  cases request.direction <;> rfl

@[simp] theorem grants_abandon_allocation (state : Connection) (direction : Http3Stream.Direction) (id : Nat) :
    grantView (Http3Engine.abandonAllocation state direction id) = grantView state := by cases direction <;> rfl

@[simp] theorem grants_early_outcome (c : Config) (state : Connection) (accepted : Bool) :
    grantView (Http3Engine.earlyOutcome c state accepted) = grantView state := by
  unfold Http3Engine.earlyOutcome
  repeat' first | rfl | split

#print axioms grants_feedback_one
#print axioms grants_request_startup
#print axioms grants_early_outcome

end Http3Engine.Refinement
