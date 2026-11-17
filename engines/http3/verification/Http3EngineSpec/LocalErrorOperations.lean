import Http3EngineSpec.LocalErrorProvenance

namespace Http3Engine.Refinement

open Classical

theorem NoNewPromotable.startup (c : Config) (state : Connection) (kind : Critical) (stream : Nat) :
    NoNewPromotable state (startup c state kind stream) := by
  intro id error ordinary
  cases kind with
  | control =>
    simp only [Http3Engine.startup, putStream, abort_count_append]
    have partition := abort_count_partition id error state.lower
    have prefixZero : abortCount id error
        [.prefix stream 0, .frame stream (.settings c.localSettings)] = 0 := by simp [abortCount]
    have controlZero : abortCount id error (state.deferredControl.map (fun frame => .frame stream frame)) = 0 := by
      simp [abortCount, List.count_eq_zero]
    rw [prefixZero, controlZero]
    omega
  | encoder | decoder => simp [Http3Engine.startup, Http3Engine.emit, putStream, abortCount]

theorem NoNewPromotable.cancelPush (c : Config) (state : Connection) (push : Nat) :
    NoNewPromotable state (cancelPush c state push) := by
  unfold Http3Engine.cancelPush
  have leading : NoNewPromotable state
      (Http3Engine.emit (putPush state push { (state.pushes push).getD {} with cancelled := true })
        [.frame (state.localControl.getD 0) (.cancelPush push)] []) := by
    intro id error ordinary
    simp [Http3Engine.emit, putPush, abortCount]
  dsimp only
  split
  · exact leading
  · exact leading.trans (.cancel _ _ _ .requestCancelled false (by simp [Promotable]))

theorem NoNewPromotable.goaway (c : Config) (state : Connection) (bound : Nat) :
    NoNewPromotable state (sendGoaway c state bound) := by
  have leading : NoNewPromotable state (emitControl { state with sentGoaway := some bound } (.goaway bound)) :=
    (NoNewPromotable.lower rfl).trans (.control _ _)
  unfold sendGoaway
  split
  · apply leading.trans
    apply NoNewPromotable.fold
    intro state push
    split
    · exact .rejectPush c state push
    · exact .refl _
  · apply leading.trans
    apply NoNewPromotable.fold
    intro state id
    split
    · split
      · exact .cancel c state id .requestRejected true (by simp [Promotable])
      · exact .refl _
    · exact .refl _

theorem NoNewPromotable.stopReading {c : Config} {state next : Connection} {id : Nat}
    (accepted : stopReading c state id = some next) : NoNewPromotable state next := by
  unfold Http3Engine.stopReading at accepted
  cases found : state.streams id with
  | none => simp [found] at accepted
  | some row =>
    simp only [found, Option.bind_eq_bind, Option.bind_some] at accepted
    split at accepted
    · cases accepted
    · cases accepted
      intro target error kind
      have different : error ≠ .noError := by intro same; simp [Promotable, same] at kind
      simp [Http3Engine.emit, abandon_lower, putStream, abortCount, Ne.symm different]

theorem NoNewPromotable.headers {c : Config} {state next : Connection} {id : Nat}
    {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (accepted : sendHeaders c state id fields sec overrideLimit = some next) : NoNewPromotable state next := by
  intro target error kind
  rw [send_headers_lower accepted]
  simp [abortCount]

theorem NoNewPromotable.data {c : Config} {state next : Connection} {id : Nat} {bytes : Bytes}
    (accepted : sendData c state id bytes = some next) : NoNewPromotable state next := by
  intro target error kind
  rw [send_data_lower accepted]
  simp [abortCount]

theorem NoNewPromotable.finish {c : Config} {state next : Connection} {id : Nat} {expected : Bool}
    (accepted : finishSending c state id expected = some next) : NoNewPromotable state next := by
  intro target error kind
  rw [finish_sending_lower accepted]
  simp [abortCount]

theorem NoNewPromotable.feedback {state next : Connection} {instruction : DecoderInstr}
    (accepted : feedbackOne state instruction = some next) : NoNewPromotable state next := by
  unfold feedbackOne at accepted
  cases found : state.localDecoder with
  | none => simp [found] at accepted
  | some id =>
    simp only [found, Option.bind_eq_bind, Option.bind_some] at accepted
    cases instruction with
    | insertCountIncrement amount =>
      simp only at accepted
      split at accepted
      · cases accepted
      · cases accepted; intro target error kind; simp [Http3Engine.emit, abortCount]
    | sectionAck stream | streamCancel stream =>
      simp only [Option.bind] at accepted
      split at accepted
      · cases accepted
      · rename_i item _
        rcases item with ⟨owed, required⟩
        simp only at accepted
        split at accepted
        · cases accepted
        · cases accepted; intro target error kind; simp [Http3Engine.emit, abortCount]

theorem NoNewPromotable.unknown (c : Config) (state : Connection) (id kind : Nat) (bytes : Bytes)
    (error : Option Error) (allowed : CanOpenUnknown c state id kind error) :
    NoNewPromotable state (openUnknown state id kind bytes error) := by
  obtain ⟨_, _, _, _, _, _, codes⟩ := allowed
  intro target fault promoting
  cases error with
  | none => simp [openUnknown, Http3Engine.emit, putStream, abortCount]
  | some code =>
    have different : fault ≠ code := by
      intro same
      subst code
      rcases codes fault rfl with none_ | ⟨numeric, chosen, _, reserved⟩
      · simp [Promotable, none_] at promoting
      · simp only [Promotable, List.mem_cons, List.not_mem_nil, or_false] at promoting
        rcases promoting with rfl | rfl | rfl | rfl | rfl <;> cases chosen
    simp [openUnknown, Http3Engine.emit, putStream, abortCount, Ne.symm different]

theorem NoNewPromotable.drain (state : Connection) (lower upper : Nat) :
    NoNewPromotable state { state with lower := state.lower.drop lower, upper := state.upper.drop upper } := by
  intro id error kind
  have reset := (List.drop_sublist lower state.lower).count_le (.reset id error)
  have stop := (List.drop_sublist lower state.lower).count_le (.stop id error)
  simp only [abortCount]
  omega

#print axioms NoNewPromotable.startup
#print axioms NoNewPromotable.goaway
#print axioms NoNewPromotable.feedback
#print axioms NoNewPromotable.unknown
#print axioms NoNewPromotable.drain

end Http3Engine.Refinement
