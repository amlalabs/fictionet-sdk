import Http3EngineSpec.FrameShape
import Http3EngineSpec.FieldPrefixRefinement

namespace Http3Engine.Refinement

def FieldPayload (raw : Http3Spec.RawFrame) (frame : Frame) (bytes : Bytes) : Prop :=
  match frame with
  | .headers _ => (Http3Spec.checkPayload raw).frame = some (.headers bytes)
  | .pushPromise push _ => (Http3Spec.checkPayload raw).frame = some (.pushPromise push bytes)
  | _ => False

theorem field_payload_withSection (raw : Http3Spec.RawFrame) (frame : Frame)
    (bytes : Bytes) (sec : Section) :
    FieldPayload raw (frame.withSection sec) bytes ↔ FieldPayload raw frame bytes := by
  cases frame <;> rfl

theorem decoded_payload_source (limits : Qpack.Limits) (c : Config) (state : Connection)
    (row : Stream) (seed frame : Frame) (raw : Http3Spec.RawFrame) (bytes : Bytes) (sec : Section)
    (wire : FieldPayload raw seed bytes)
    (message : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (reading : row.receivingOpen = true) (placed : placementError c state row frame = none)
    (parsed : decodePeerFields limits c state row seed bytes = .ok frame)
    (hasSection : frame.sec = some sec) :
    ∃ pfx lines, FieldPayload raw frame bytes ∧
      Qpack.Interface.readSection limits bytes = .ok (pfx, lines) ∧
      sec = (StartedSection.arrive (settingsValues c.localSettings).table
        state.qpack.decoding.insertCount none pfx).section lines := by
  have seedPlaced : placementError c state row seed = none := by
    rcases decoded_fields_shape limits c state row seed frame bytes parsed with same | ⟨other, same⟩
    · simpa only [same] using placed
    · simpa only [same, placement_withSection] using placed
  obtain ⟨pfx, lines, read, same⟩ :=
    decoded_fields_parsed limits c state row seed frame bytes message reading seedPlaced parsed
  subst frame
  refine ⟨pfx, lines, (field_payload_withSection _ _ _ _).mpr wire, read, ?_⟩
  cases seed <;> simp only [FieldPayload] at wire
  all_goals simpa only [Frame.withSection, Frame.sec, Option.some.injEq] using hasSection.symm

/-- For an admitted field frame in a valid message position, the source
is the actual HTTP payload and its actual QPACK prefix/representations.
The arrival table count determines both saved prefix values. -/
theorem decoded_section_source (limits : Qpack.Limits) (c : Config) (state : Connection)
    (row : Stream) (raw : Http3Spec.RawFrame) (frame : Frame) (sec : Section)
    (message : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (reading : row.receivingOpen = true) (placed : placementError c state row frame = none)
    (parsed : decodePeerFrame limits c state row raw = .ok frame) (hasSection : frame.sec = some sec) :
    ∃ bytes pfx lines, FieldPayload raw frame bytes ∧
      Qpack.Interface.readSection limits bytes = .ok (pfx, lines) ∧
      sec = (StartedSection.arrive (settingsValues c.localSettings).table
        state.qpack.decoding.insertCount none pfx).section lines := by
  unfold decodePeerFrame at parsed
  split_ifs at parsed
  · cases parsed
    cases hasSection
  · cases payload : (Http3Spec.checkPayload raw).frame with
    | none => simp [payload] at parsed
    | some protocolFrame =>
      cases protocolFrame <;> simp only [payload] at parsed
      case headers bytes =>
        refine ⟨bytes, ?_⟩
        exact decoded_payload_source limits c state row (.headers ⟨0, 0, 0, false, 0, []⟩)
          frame raw bytes sec payload message reading placed parsed hasSection
      case pushPromise push bytes =>
        refine ⟨bytes, ?_⟩
        exact decoded_payload_source limits c state row (.pushPromise push ⟨0, 0, 0, false, 0, []⟩)
          frame raw bytes sec payload message reading placed parsed hasSection
      all_goals cases parsed; cases hasSection

#print axioms field_payload_withSection
#print axioms decoded_payload_source
#print axioms decoded_section_source

end Http3Engine.Refinement
