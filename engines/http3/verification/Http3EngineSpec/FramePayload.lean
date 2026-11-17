import Http3EngineSpec.FrameSectionSource
import Http3EngineSpec.ControlDispatchRefinement

namespace Http3Engine.Refinement

/-- The HTTP payload interpretation is preserved even when placement
rejects a field frame before reading its QPACK body. -/
def PayloadMatches (raw : Http3Spec.RawFrame) : Frame → Prop
  | .data bytes => (Http3Spec.checkPayload raw).frame = some (.data bytes)
  | .headers _ => ∃ bytes, (Http3Spec.checkPayload raw).frame = some (.headers bytes)
  | .cancelPush push => (Http3Spec.checkPayload raw).frame = some (.cancelPush push)
  | .settings settings => (Http3Spec.checkPayload raw).frame = some (.settings settings)
  | .pushPromise push _ => ∃ bytes, (Http3Spec.checkPayload raw).frame = some (.pushPromise push bytes)
  | .goaway bound => (Http3Spec.checkPayload raw).frame = some (.goaway bound)
  | .maxPushId push => (Http3Spec.checkPayload raw).frame = some (.maxPushId push)
  | .unknown kind bytes => kind = raw.type ∧ bytes = raw.payload

theorem payload_matches_section (raw : Http3Spec.RawFrame) (frame : Frame) (sec : Section) :
    PayloadMatches raw (frame.withSection sec) ↔ PayloadMatches raw frame := by
  cases frame <;> rfl

theorem decoded_fields_payload (limits : Qpack.Limits) (c : Config) (state : Connection)
    (row : Stream) (seed frame : Frame) (raw : Http3Spec.RawFrame) (bytes : Bytes)
    (source : PayloadMatches raw seed)
    (parsed : decodePeerFields limits c state row seed bytes = .ok frame) :
    PayloadMatches raw frame := by
  rcases decoded_fields_shape limits c state row seed frame bytes parsed with rfl | ⟨sec, rfl⟩
  · exact source
  · exact (payload_matches_section _ _ _).mpr source

theorem decoded_frame_payload (limits : Qpack.Limits) (c : Config) (state : Connection)
    (row : Stream) (raw : Http3Spec.RawFrame) (frame : Frame)
    (parsed : decodePeerFrame limits c state row raw = .ok frame) : PayloadMatches raw frame := by
  unfold decodePeerFrame at parsed
  split_ifs at parsed
  · cases parsed
    exact ⟨rfl, rfl⟩
  · cases payload : (Http3Spec.checkPayload raw).frame with
    | none => simp [payload] at parsed
    | some protocolFrame =>
      cases protocolFrame <;> simp only [payload] at parsed
      case headers bytes =>
        exact decoded_fields_payload limits c state row (.headers ⟨0, 0, 0, false, 0, []⟩)
          frame raw bytes ⟨bytes, payload⟩ parsed
      case pushPromise push bytes =>
        exact decoded_fields_payload limits c state row (.pushPromise push ⟨0, 0, 0, false, 0, []⟩)
          frame raw bytes ⟨bytes, payload⟩ parsed
      case unknown kind bytes =>
        cases parsed
        exact ⟨(payload_unknown raw kind bytes payload).1, (payload_unknown raw kind bytes payload).2.1⟩
      all_goals cases parsed; exact payload

theorem promise_payload_clean {raw : Http3Spec.RawFrame} {push : Nat} {bytes : Bytes}
    (parsed : (Http3Spec.checkPayload raw).frame = some (.pushPromise push bytes)) :
    Http3Spec.checkPayload raw = { frame := some (.pushPromise push bytes) } ∧ VarInt push := by
  have type := payload_frame_type raw (.pushPromise push bytes) parsed
  simp only [Http3Spec.Frame.type] at type
  simp only [Http3Spec.checkPayload, ← type, Http3Spec.isReservedH2FrameType,
    Http3Spec.FrameType.pushPromise, Http3Spec.FrameType.data, Http3Spec.FrameType.headers,
    Http3Spec.FrameType.cancelPush, Http3Spec.FrameType.settings] at parsed ⊢
  norm_num at parsed ⊢
  cases integer : Http3Spec.decodeVarint raw.payload with
  | none => simp [integer] at parsed
  | some pair =>
    rcases pair with ⟨value, rest⟩
    simp only [integer, Option.some.injEq, Http3Spec.Frame.pushPromise.injEq] at parsed
    rcases parsed with ⟨rfl, rfl⟩
    exact ⟨by simp, parsed_varint_admitted integer⟩

#print axioms decoded_frame_payload
#print axioms promise_payload_clean

end Http3Engine.Refinement
