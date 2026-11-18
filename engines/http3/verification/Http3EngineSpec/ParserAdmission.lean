import Http3EngineSpec.InputRefinement

/-! Parser admission is derived from actual byte reads. The new decoded
event domains exclude fabricated semantic inputs without excluding a frame
the adapter has read and whose ordered dependencies are ready. -/

namespace Http3Engine.Refinement

def ParserEventSource (state : Connection) : Event → Prop
  | .prefix id _ _ => ParserSource state id .prefix
  | .pushId id _ => ParserSource state id .pushPrefix
  | .encoder id _ => ParserSource state id .encoder
  | .decoder id _ => ParserSource state id .decoder
  | .frame id _ _ _ _ => ∃ row, state.streams id = some row ∧ FramedSource row
  | .unknownData id _ => ∃ row, state.streams id = some row ∧ row.kind = .ignored
  | _ => True

def ScalarRanges : Event → Prop
  | .prefix _ kind _ => VarInt kind
  | .pushId _ push => VarInt push
  | _ => True

theorem frame_input_source {adapter : Interface.Adapter} {c : Config} {state : Connection}
    {id : Nat} {row : Stream} {raw : Http3Spec.RawFrame}
    (found : state.streams id = some row) (source : FramedSource row) :
    ParserEventSource state (Interface.frameInput adapter c state id row raw) := by
  rw [frameInput_decode]
  split
  · trivial
  · exact ⟨row, found, source⟩

theorem readNext_source {adapter : Interface.Adapter} {c : Config} {state : Connection}
    {id : Nat} {bytes rest : Bytes} {event : Event}
    (delivered : Interface.readNext adapter c state id bytes = .input event rest) :
    ParserEventSource state event := by
  cases found : state.streams id with
  | none => simp [Interface.readNext, found] at delivered
  | some row =>
    have live : row.receivingOpen = true := by
      cases open_ : row.receivingOpen
      · simp [Interface.readNext, found, open_] at delivered
      · rfl
    cases bytes with
    | nil => simp [Interface.readNext, found, live] at delivered
    | cons first tail =>
      simp only [Interface.readNext, found, live, Bool.not_true, Bool.false_eq_true, ite_false] at delivered
      cases kind : row.kind <;> simp only [kind] at delivered
      all_goals (repeat' split at delivered) <;> cases delivered
      all_goals first
        | trivial
        | exact ⟨row, found, live, kind⟩
        | exact ⟨row, found, kind⟩
        | exact frame_input_source found (by simp [FramedSource, live, kind])

theorem readNext_scalar_ranges {adapter : Interface.Adapter} {c : Config} {state : Connection}
    {id : Nat} {bytes rest : Bytes} {event : Event}
    (delivered : Interface.readNext adapter c state id bytes = .input event rest) : ScalarRanges event := by
  unfold Interface.readNext at delivered
  split at delivered
  · cases delivered
  · split at delivered
    · cases delivered
    · split at delivered
      · cases delivered
      · split at delivered
        all_goals (repeat' split at delivered) <;> cases delivered
        all_goals first
          | trivial
          | exact parsed_varint_admitted (by assumption)
          | (rw [frameInput_decode]; split <;> trivial)

/-- Dispatch and scalar range guards hold for actual parser results. -/
theorem readNext_prefix_admitted {adapter : Interface.Adapter} {c : Config} {state : Connection}
    {id kind : Nat} {stop : Bool} {bytes rest : Bytes}
    (delivered : Interface.readNext adapter c state id bytes = .input (.prefix id kind stop) rest) :
    CoreStep c state (.prefix id kind stop) (peerPrefix c state id kind stop) :=
  .prefix state id kind stop (readNext_scalar_ranges delivered) (readNext_source delivered)

theorem readNext_push_id_admitted {adapter : Interface.Adapter} {c : Config} {state : Connection}
    {id push : Nat} {bytes rest : Bytes}
    (delivered : Interface.readNext adapter c state id bytes = .input (.pushId id push) rest) :
    CoreStep c state (.pushId id push) (peerPushId c state id push) :=
  .pushId state id push (readNext_scalar_ranges delivered) (readNext_source delivered)

theorem frame_input_admitted {adapter : Interface.Adapter} {c : Config} {state : Connection}
    {id : Nat} {row : Stream} {raw : Http3Spec.RawFrame} {frame : Frame}
    (found : state.streams id = some row) (source : FramedSource row)
    (typeBound : VarInt raw.type) (lengthBound : VarInt raw.payload.length)
    (input : Interface.frameInput adapter c state id row raw =
      .frame id frame adapter.policy.rejectDuplicates adapter.policy.rejectExcess adapter.policy.repair)
    (ready : FrameReady state id frame) :
    CoreStep c state (.frame id frame adapter.policy.rejectDuplicates
      adapter.policy.rejectExcess adapter.policy.repair)
      (receiveFrame c state id frame adapter.policy.rejectDuplicates
        adapter.policy.rejectExcess adapter.policy.repair) := by
  rw [frameInput_decode] at input
  cases parsed : decodePeerFrame (adapter.sectionLimits c) c state row raw with
  | error fault => simp [parsed] at input
  | ok value =>
    simp only [parsed, Event.frame.injEq] at input
    have same : value = frame := input.2.1
    subst value
    have decoded : (decodePeerFrame (adapter.sectionLimits c) c state row raw).toOption.isSome = true := by
      simp [parsed, Except.toOption]
    have computed : decodedPeerFrame (adapter.sectionLimits c) c state row raw = frame := by
      simp [decodedPeerFrame, parsed, Except.toOption]
    simpa only [computed] using CoreStep.frame state id raw (adapter.sectionLimits c) row
      adapter.policy.rejectDuplicates adapter.policy.rejectExcess adapter.policy.repair
      found source typeBound lengthBound decoded (by simpa only [computed] using ready)

theorem readNext_frame_source {adapter : Interface.Adapter} {c : Config} {state : Connection}
    {id : Nat} {bytes rest : Bytes} {frame : Frame} {duplicates excess repair : Bool}
    (delivered : Interface.readNext adapter c state id bytes =
      .input (.frame id frame duplicates excess repair) rest) :
    ∃ row raw, state.streams id = some row ∧ FramedSource row ∧
      Http3Spec.splitFrame bytes = some (raw, rest) ∧
      Interface.frameInput adapter c state id row raw = .frame id frame duplicates excess repair := by
  cases found : state.streams id with
  | none => simp [Interface.readNext, found] at delivered
  | some row =>
    have live : row.receivingOpen = true := by
      cases open_ : row.receivingOpen
      · simp [Interface.readNext, found, open_] at delivered
      · rfl
    cases bytes with
    | nil => simp [Interface.readNext, found, live] at delivered
    | cons first tail =>
      simp only [Interface.readNext, found, live, Bool.not_true, Bool.false_eq_true, ite_false] at delivered
      cases kind : row.kind <;> simp only [kind] at delivered
      all_goals (repeat' split at delivered) <;> (try cases delivered)
      all_goals
        rename_i raw suffix parsed
        obtain ⟨event, rfl⟩ := Interface.Read.input.inj delivered
        exact ⟨row, raw, rfl, by simp [FramedSource, live, kind], parsed, event⟩

/-- A ready complete frame read by the adapter still has its engine
transition. Range checks follow from the frame header's varints. -/
theorem readNext_frame_admitted {adapter : Interface.Adapter} {c : Config} {state : Connection}
    {id : Nat} {bytes rest : Bytes} {frame : Frame}
    (delivered : Interface.readNext adapter c state id bytes =
      .input (.frame id frame adapter.policy.rejectDuplicates
        adapter.policy.rejectExcess adapter.policy.repair) rest)
    (ready : FrameReady state id frame) :
    CoreStep c state (.frame id frame adapter.policy.rejectDuplicates
      adapter.policy.rejectExcess adapter.policy.repair)
      (receiveFrame c state id frame adapter.policy.rejectDuplicates
        adapter.policy.rejectExcess adapter.policy.repair) := by
  obtain ⟨row, raw, found, source, parsed, input⟩ := readNext_frame_source delivered
  have bounds := Http3Spec.split_frame_bounds parsed
  apply frame_input_admitted found source _ _ input ready
  · unfold VarInt Http3Spec.varintMax Wire.Varint.max
    omega
  · unfold VarInt Http3Spec.varintMax Wire.Varint.max
    omega

#print axioms frame_input_admitted
#print axioms readNext_frame_source
#print axioms readNext_frame_admitted
#print axioms readNext_source
#print axioms readNext_scalar_ranges
#print axioms readNext_prefix_admitted
#print axioms readNext_push_id_admitted

end Http3Engine.Refinement
