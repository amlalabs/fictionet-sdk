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

#print axioms payload_frame_type
#print axioms decoded_fields_type
#print axioms decoded_frame_type

end Http3Engine.Refinement
