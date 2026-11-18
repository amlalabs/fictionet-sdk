import Http3EngineSpec.DecodedHeadersRefinement

/-! Locally sent QPACK decoder instructions are steps of the QPACK decoder:
each one is permitted by `Qpack.DecoderMaySend` and leaves exactly the state
`Qpack.DecoderState.afterSend`. RFC 9204 sections 2.1.4, 2.2.2 and 4.4. -/

namespace Http3Engine.Refinement

/-- Stream Cancellations the engine owes but has not yet sent. -/
def pendingCancellations (state : Connection) : List Nat :=
  state.qpack.feedback.filterMap fun item => match item.1 with
    | .streamCancel id => some id
    | _ => none

/-- The engine's decoding side as the QPACK decoder state. The capacity and
blocked-stream limit are the local SETTINGS (RFC 9204 section 3.2.3), the
table is the decoding table, the Known Received Count is the count this
decoder has reported, and the owed acknowledgments and cancellations are the
queued feedback (RFC 9204 sections 2.1.4, 2.2.2). Held sections use the same
dependency view as `sectionContext`. -/
def decoderView (c : Config) (state : Connection) : Qpack.DecoderState :=
  { sectionContext c state with
    knownReceived := state.qpack.reportedReceived
    toAck := pendingAcknowledgments state
    abandoned := pendingCancellations state }

/-- A sent decoder instruction is queued on the local decoder stream and is
one transition of the QPACK decoder, under any decoder policy. -/
def LocalFeedbackRefines (c : Config) (state : Connection) (event : Event) (next : Connection) : Prop :=
  match event with
  | .feedback instruction =>
      ∃ id, state.localDecoder = some id ∧
        next.lower = state.lower ++ [.decoder id instruction] ∧
        ∀ policy, Qpack.DecoderStep Qpack.floorLimits policy (decoderView c state)
          (.feedback instruction instruction.encode) (decoderView c next)
  | _ => True

private def ackOf (item : DecoderInstr × Nat) : Option (Nat × Nat) :=
  match item.1 with
  | .sectionAck id => some (id, item.2)
  | _ => none

private def cancelOf (item : DecoderInstr × Nat) : Option Nat :=
  match item.1 with
  | .streamCancel id => some id
  | _ => none

@[simp] private theorem ackOf_ack (id count : Nat) : ackOf (.sectionAck id, count) = some (id, count) := rfl
@[simp] private theorem ackOf_cancel (id count : Nat) : ackOf (.streamCancel id, count) = none := rfl
@[simp] private theorem ackOf_increment (amount count : Nat) :
    ackOf (.insertCountIncrement amount, count) = none := rfl
@[simp] private theorem cancelOf_ack (id count : Nat) : cancelOf (.sectionAck id, count) = none := rfl
@[simp] private theorem cancelOf_cancel (id count : Nat) : cancelOf (.streamCancel id, count) = some id := rfl
@[simp] private theorem cancelOf_increment (amount count : Nat) :
    cancelOf (.insertCountIncrement amount, count) = none := rfl

private theorem found_ack (items : List (DecoderInstr × Nat)) (sid : Nat) {owed : DecoderInstr}
    {required : Nat}
    (found : items.find? (fun item => item.1 == .sectionAck sid) = some (owed, required)) :
    owed = .sectionAck sid ∧
      (items.filterMap ackOf).find? (fun p => p.1 == sid) = some (sid, required) ∧
      (items.erase (owed, required)).filterMap ackOf = (items.filterMap ackOf).erase (sid, required) ∧
      (items.erase (owed, required)).filterMap cancelOf = items.filterMap cancelOf := by
  induction items with
  | nil => simp at found
  | cons head rest ih =>
    obtain ⟨instruction, count⟩ := head
    cases instruction with
    | sectionAck other =>
      by_cases same : other = sid
      · subst other
        simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at found
        obtain ⟨rfl, rfl⟩ := found
        simp [List.filterMap_cons]
      · have unequal : (Qpack.DecoderInstr.sectionAck other == Qpack.DecoderInstr.sectionAck sid) = false := by
          simpa using same
        rw [List.find?_cons, unequal] at found
        obtain ⟨rfl, located, acks, cancels⟩ := ih found
        simp [List.filterMap_cons, same, located, acks, cancels]
    | streamCancel other =>
      simp only [List.find?_cons] at found
      obtain ⟨rfl, located, acks, cancels⟩ := ih found
      simp [List.filterMap_cons, located, acks, cancels]
    | insertCountIncrement other =>
      simp only [List.find?_cons] at found
      obtain ⟨rfl, located, acks, cancels⟩ := ih found
      simp [List.filterMap_cons, located, acks, cancels]

private theorem found_cancel (items : List (DecoderInstr × Nat)) (sid : Nat) {owed : DecoderInstr}
    {required : Nat}
    (found : items.find? (fun item => item.1 == .streamCancel sid) = some (owed, required)) :
    owed = .streamCancel sid ∧ sid ∈ items.filterMap cancelOf ∧
      (items.erase (owed, required)).filterMap cancelOf = (items.filterMap cancelOf).erase sid ∧
      (items.erase (owed, required)).filterMap ackOf = items.filterMap ackOf := by
  induction items with
  | nil => simp at found
  | cons head rest ih =>
    obtain ⟨instruction, count⟩ := head
    cases instruction with
    | streamCancel other =>
      by_cases same : other = sid
      · subst other
        simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at found
        obtain ⟨rfl, rfl⟩ := found
        simp [List.filterMap_cons]
      · have unequal : (Qpack.DecoderInstr.streamCancel other == Qpack.DecoderInstr.streamCancel sid) = false := by
          simpa using same
        rw [List.find?_cons, unequal] at found
        obtain ⟨rfl, member, cancels, acks⟩ := ih found
        simp [List.filterMap_cons, same, member, acks, cancels]
    | sectionAck other =>
      simp only [List.find?_cons] at found
      obtain ⟨rfl, member, cancels, acks⟩ := ih found
      simp [List.filterMap_cons, member, acks, cancels]
    | insertCountIncrement other =>
      simp only [List.find?_cons] at found
      obtain ⟨rfl, member, cancels, acks⟩ := ih found
      simp [List.filterMap_cons, member, acks, cancels]

private theorem acks_eq (state : Connection) :
    pendingAcknowledgments state = state.qpack.feedback.filterMap ackOf := rfl

private theorem cancels_eq (state : Connection) :
    pendingCancellations state = state.qpack.feedback.filterMap cancelOf := rfl

/-- RFC 9204 section 4.4: every admitted `feedbackOne` is a decoder
feedback step, and its output is that instruction on the local decoder stream. -/
theorem feedback_one_refines (c : Config) {state next : Connection} {instruction : DecoderInstr}
    (admitted : feedbackOne state instruction = some next) :
    LocalFeedbackRefines c state (.feedback instruction) next := by
  classical
  unfold feedbackOne at admitted
  cases decoder : state.localDecoder with
  | none => simp [decoder] at admitted
  | some id =>
    simp only [decoder, Option.bind_eq_bind, Option.bind_some] at admitted
    refine ⟨id, decoder, ?_⟩
    cases instruction with
    | insertCountIncrement amount =>
      simp only at admitted
      split at admitted
      · cases admitted
      · rename_i allowed
        cases admitted
        refine ⟨rfl, fun policy => ?_⟩
        have permitted : Qpack.DecoderMaySend (decoderView c state) (.insertCountIncrement amount) := by
          simp only [Qpack.DecoderMaySend, decoderView, sectionContext, tableView]
          omega
        have after : decoderView c (emit { state with qpack := { state.qpack with
            reportedReceived := state.qpack.reportedReceived + amount } }
            [.decoder id (.insertCountIncrement amount)] []) =
            (decoderView c state).afterSend (.insertCountIncrement amount) := by
          simp [decoderView, sectionContext, Qpack.DecoderState.afterSend, emit,
            pendingAcknowledgments, pendingCancellations, dependencyCounts]
        have step := Qpack.DecoderStep.feedback (lim := Qpack.floorLimits) (pol := policy) permitted
          (Qpack.Satisfiable.codec_meets.writeDecoder _)
        rw [← after] at step
        exact step
    | sectionAck sid =>
      simp only at admitted
      cases found : state.qpack.feedback.find? (fun item => item.1 == .sectionAck sid) with
      | none => simp [found] at admitted
      | some item =>
        obtain ⟨owed, required⟩ := item
        obtain ⟨owedSame, located, acks, cancels⟩ := found_ack _ sid found
        subst owedSame
        simp only [found, Option.bind_some, ne_eq, not_true_eq_false, ite_false,
          Option.some.injEq] at admitted
        subst admitted
        refine ⟨rfl, fun policy => ?_⟩
        have permitted : Qpack.DecoderMaySend (decoderView c state) (.sectionAck sid) := by
          refine ⟨required, ?_⟩
          have member := List.mem_of_find?_eq_some located
          simpa [decoderView, acks_eq] using member
        have after : decoderView c (emit { state with qpack := { state.qpack with
            feedback := state.qpack.feedback.erase (.sectionAck sid, required),
            reportedReceived := max state.qpack.reportedReceived required } }
            [.decoder id (.sectionAck sid)] []) =
            (decoderView c state).afterSend (.sectionAck sid) := by
          have located' : (pendingAcknowledgments state).find? (fun p => p.1 == sid) =
              some (sid, required) := by rw [acks_eq]; exact located
          simp only [Qpack.DecoderState.afterSend, decoderView, located']
          simp [sectionContext, emit, acks_eq, cancels_eq, acks, cancels, dependencyCounts]
        have step := Qpack.DecoderStep.feedback (lim := Qpack.floorLimits) (pol := policy) permitted
          (Qpack.Satisfiable.codec_meets.writeDecoder _)
        rw [← after] at step
        exact step
    | streamCancel sid =>
      simp only at admitted
      cases found : state.qpack.feedback.find? (fun item => item.1 == .streamCancel sid) with
      | none => simp [found] at admitted
      | some item =>
        obtain ⟨owed, required⟩ := item
        obtain ⟨owedSame, member, cancels, acks⟩ := found_cancel _ sid found
        subst owedSame
        simp only [found, Option.bind_some, ne_eq, not_true_eq_false, ite_false,
          Option.some.injEq] at admitted
        subst admitted
        refine ⟨rfl, fun policy => ?_⟩
        have permitted : Qpack.DecoderMaySend (decoderView c state) (.streamCancel sid) := by
          simpa [Qpack.DecoderMaySend, decoderView, cancels_eq] using member
        have after : decoderView c (emit { state with qpack := { state.qpack with
            feedback := state.qpack.feedback.erase (.streamCancel sid, required),
            reportedReceived := state.qpack.reportedReceived } }
            [.decoder id (.streamCancel sid)] []) =
            (decoderView c state).afterSend (.streamCancel sid) := by
          simp [Qpack.DecoderState.afterSend, decoderView, sectionContext, emit, acks_eq,
            cancels_eq, acks, cancels, dependencyCounts]
        have step := Qpack.DecoderStep.feedback (lim := Qpack.floorLimits) (pol := policy) permitted
          (Qpack.Satisfiable.codec_meets.writeDecoder _)
        rw [← after] at step
        exact step

theorem core_local_feedback_refines {c : Config} {state next : Connection} {event : Event}
    (step : CoreStep c state event next) : LocalFeedbackRefines c state event next := by
  cases step <;> try trivial
  case feedbackOne instruction admitted => exact feedback_one_refines c admitted

#print axioms feedback_one_refines
#print axioms core_local_feedback_refines

end Http3Engine.Refinement
