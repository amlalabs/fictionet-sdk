import Http3EngineSpec.InputRefinement

namespace Http3Engine.Refinement

def frameType : Frame → Nat
  | .data _ => Http3Spec.FrameType.data
  | .headers _ => Http3Spec.FrameType.headers
  | .cancelPush _ => Http3Spec.FrameType.cancelPush
  | .settings _ => Http3Spec.FrameType.settings
  | .pushPromise _ _ => Http3Spec.FrameType.pushPromise
  | .goaway _ => Http3Spec.FrameType.goaway
  | .maxPushId _ => Http3Spec.FrameType.maxPushId
  | .unknown kind _ => kind

theorem payload_frame_type (raw : Http3Spec.RawFrame) (frame : Http3Spec.Frame)
    (parsed : (Http3Spec.checkPayload raw).frame = some frame) : frame.type = raw.type := by
  unfold Http3Spec.checkPayload at parsed
  dsimp only at parsed
  split at parsed
  · cases parsed
  all_goals
    repeat' split at parsed
    all_goals simp_all [Http3Spec.Frame.type]
    all_goals subst frame; simp_all

theorem withSection_type (frame : Frame) (sec : Section) :
    frameType (frame.withSection sec) = frameType frame := by cases frame <;> rfl

theorem payload_unknown (raw : Http3Spec.RawFrame) (kind : Nat) (bytes : Bytes)
    (parsed : (Http3Spec.checkPayload raw).frame = some (.unknown kind bytes)) :
    kind = raw.type ∧ bytes = raw.payload ∧ Http3Spec.isDefinedFrameType kind = false ∧
      Http3Spec.isReservedH2FrameType kind = false := by
  unfold Http3Spec.checkPayload at parsed
  dsimp only at parsed
  repeat' split at parsed
  all_goals simp_all [Http3Spec.isDefinedFrameType]

theorem decoded_fields_shape (limits : Qpack.Limits) (c : Config) (state : Connection)
    (row : Stream) (frame result : Frame) (bytes : Bytes)
    (parsed : decodePeerFields limits c state row frame bytes = .ok result) :
    result = frame ∨ ∃ sec, result = frame.withSection sec := by
  unfold decodePeerFields at parsed
  split_ifs at parsed
  · split at parsed
    · cases parsed
    · cases parsed
      exact Or.inr ⟨_, rfl⟩
  · cases parsed
    exact Or.inl rfl

theorem decoded_fields_type (limits : Qpack.Limits) (c : Config) (state : Connection)
    (row : Stream) (frame result : Frame) (bytes : Bytes)
    (parsed : decodePeerFields limits c state row frame bytes = .ok result) :
    frameType result = frameType frame := by
  unfold decodePeerFields at parsed
  split_ifs at parsed
  · split at parsed
    · cases parsed
    · cases parsed
      exact withSection_type _ _
  · cases parsed
    rfl

theorem placement_withSection (c : Config) (state : Connection) (row : Stream)
    (frame : Frame) (sec : Section) :
    placementError c state row (frame.withSection sec) = placementError c state row frame := by
  cases frame <;> cases row.kind <;> rfl

/-- A field section in a permitted message position is read from its
actual payload. Its RIC and Base are computed at arrival, never supplied
independently of the wire prefix. -/
theorem decoded_fields_parsed (limits : Qpack.Limits) (c : Config) (state : Connection)
    (row : Stream) (frame result : Frame) (bytes : Bytes)
    (message : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (reading : row.receivingOpen = true) (placed : placementError c state row frame = none)
    (parsed : decodePeerFields limits c state row frame bytes = .ok result) :
    ∃ pfx lines, Qpack.Interface.readSection limits bytes = .ok (pfx, lines) ∧
      result = frame.withSection ((StartedSection.arrive (settingsValues c.localSettings).table
        state.qpack.decoding.insertCount none pfx).section lines) := by
  have active : ((match row.kind with | .request | .push _ => true | _ => false) &&
      row.receivingOpen && (placementError c state row frame).isNone) = true := by
    rcases message with request | ⟨push, pushed⟩ <;> simp [*]
  unfold decodePeerFields at parsed
  split_ifs at parsed with chosen
  · cases decoded : Qpack.Interface.readSection limits bytes with
    | error fault => simp [decoded] at parsed
    | ok pair =>
      rcases pair with ⟨pfx, lines⟩
      simp only [decoded, Except.ok.injEq] at parsed
      exact ⟨pfx, lines, rfl, parsed.symm⟩
  · exact False.elim (chosen active)

theorem decoded_frame_type (limits : Qpack.Limits) (c : Config) (state : Connection)
    (row : Stream) (raw : Http3Spec.RawFrame) (frame : Frame)
    (parsed : decodePeerFrame limits c state row raw = .ok frame) :
    frameType frame = raw.type := by
  unfold decodePeerFrame at parsed
  split_ifs at parsed
  · cases parsed
    rfl
  · split at parsed
    · cases parsed
    all_goals
      first
      | exact (decoded_fields_type _ _ _ _ _ _ _ parsed).trans
          (by simpa only [frameType, Http3Spec.Frame.type] using payload_frame_type _ _ (by assumption))
      | cases parsed; exact payload_frame_type _ _ (by assumption)

theorem step_frame_source {c : Config} {before after : Connection} {id : Nat}
    {frame : Frame} {duplicates excess recover : Bool}
    (step : Step c before (.frame id frame duplicates excess recover) after) :
    ∃ row, before.streams id = some row ∧ FramedSource row := by
  have coreSource {next : Connection}
      (core : CoreStep c before (.frame id frame duplicates excess recover) next) :
      ∃ row, before.streams id = some row ∧ FramedSource row := by
    cases core
    exact ⟨_, by assumption, by assumption⟩
  rcases step with ⟨_, _, _, _, result, _, _⟩ | ⟨_, _, drain, _⟩
  · cases result <;> first
      | exact coreSource (by assumption)
      | contradiction
  · cases drain

theorem decoded_unknown_kind (limits : Qpack.Limits) (c : Config) (state : Connection)
    (row : Stream) (raw : Http3Spec.RawFrame) (kind : Nat) (bytes : Bytes)
    (parsed : decodePeerFrame limits c state row raw = .ok (.unknown kind bytes))
    (bounded : VarInt raw.type) :
    Http3Spec.isReservedH2FrameType kind = true ∨ UnknownFrame kind := by
  unfold decodePeerFrame at parsed
  split_ifs at parsed with reserved
  · cases parsed
    exact Or.inl reserved
  · split at parsed <;> try cases parsed
    all_goals
      first
      | (have shape := decoded_fields_shape _ _ _ _ _ _ _ parsed
         rcases shape with impossible | ⟨sec, impossible⟩ <;> cases impossible)
      | (have shape := payload_unknown _ _ _ (by assumption)
         exact Or.inr ⟨by simpa only [shape.1] using bounded, shape.2.2.1, shape.2.2.2⟩)

/-- The frame type used by placement rules is the actual parsed wire
type, on the actual live receiving row whose grammar permits frames. -/
theorem step_frame_shape {c : Config} {before after : Connection} {id : Nat}
    {frame : Frame} {duplicates excess recover : Bool}
    (step : Step c before (.frame id frame duplicates excess recover) after) :
    ∃ limits raw row bytes, before.streams id = some row ∧ FramedSource row ∧
      Http3Spec.splitFrame bytes = some (raw, []) ∧
      decodePeerFrame limits c before row raw = .ok frame ∧ frameType frame = raw.type := by
  obtain ⟨limits, raw, row, bytes, found, parsed, decoded⟩ := step_frame_parsed step
  obtain ⟨actual, same, source⟩ := step_frame_source step
  rw [found] at same
  cases same
  exact ⟨limits, raw, row, bytes, found, source, parsed, decoded,
    decoded_frame_type limits c before row raw frame decoded⟩

#print axioms payload_frame_type
#print axioms payload_unknown
#print axioms decoded_fields_shape
#print axioms decoded_fields_type
#print axioms placement_withSection
#print axioms decoded_fields_parsed
#print axioms decoded_frame_type
#print axioms decoded_unknown_kind
#print axioms step_frame_source
#print axioms step_frame_shape

end Http3Engine.Refinement
