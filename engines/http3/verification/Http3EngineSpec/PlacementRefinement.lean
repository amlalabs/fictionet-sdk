import Http3EngineSpec.FrameShape
import Http3EngineSpec.ReceivingHeadersRefinement

namespace Http3Engine.Refinement

theorem control_missing_settings (connection : Http3Spec.ConnState)
    (raw : Http3Spec.RawFrame) (notSettings : raw.type ≠ Http3Spec.FrameType.settings) :
    Http3Spec.Err.conn .missingSettings ∈ (Http3Spec.controlFrame connection false raw).must := by
  simp [Http3Spec.controlFrame, notSettings, Http3Spec.errIf]

theorem control_message_frame (connection : Http3Spec.ConnState) (seen : Bool)
    (raw : Http3Spec.RawFrame)
    (message : raw.type = Http3Spec.FrameType.data ∨ raw.type = Http3Spec.FrameType.headers ∨
      raw.type = Http3Spec.FrameType.pushPromise) :
    Http3Spec.Err.conn .frameUnexpected ∈ (Http3Spec.controlFrame connection seen raw).must := by
  rcases message with data | headers | promise <;>
    simp [Http3Spec.controlFrame, *, Http3Spec.errIf]

theorem message_control_frame (connection : Http3Spec.ConnState) (kind : Http3Spec.MsgKind)
    (message : Http3Spec.MsgState) (reject : Bool) (make : Http3Spec.MsgState → Http3Spec.StreamState)
    (raw : Http3Spec.RawFrame) (fields : List FieldLine) (recover : Bool)
    (control : raw.type = Http3Spec.FrameType.cancelPush ∨ raw.type = Http3Spec.FrameType.settings ∨
      raw.type = Http3Spec.FrameType.goaway ∨ raw.type = Http3Spec.FrameType.maxPushId) :
    Http3Spec.Err.conn .frameUnexpected ∈
      (Http3Spec.decodedMessageFrame connection kind message reject make raw fields recover).must := by
  rcases control with cancel | settings | goaway | maximum <;>
    simp [Http3Spec.decodedMessageFrame, *, Http3Spec.errIf]

theorem misplaced_headers (c : Config) (state : Connection) (row : Stream) (sec : Section)
    (connection : Http3Spec.ConnState) (kind : Http3Spec.MsgKind) (interim reject recover : Bool)
    (make : Http3Spec.MsgState → Http3Spec.StreamState) (payload : Bytes) (fields : List FieldLine)
    (source : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (misplaced : placementError c state row (.headers sec) = some .frameUnexpected) :
    Http3Spec.Err.conn .frameUnexpected ∈
      (Http3Spec.decodedMessageFrame connection kind (receivingMeaning row interim) reject make
        ⟨Http3Spec.FrameType.headers, payload⟩ fields recover).must := by
  have phase : row.tunnel = true ∨ row.receiving.phase = .trailers ∨
      row.receiving.phase = .finished ∨ row.receiving.phase = .abandoned := by
    rcases source with request | ⟨push, pushed⟩ <;>
      cases tunnel : row.tunnel <;>
      simp_all [placementError, Bool.or_eq_true, beq_iff_eq] <;> tauto
  rcases phase with tunnel | trailers | finished | abandoned
  all_goals
    simp [Http3Spec.decodedMessageFrame, Http3Spec.msgFrame, receivingMeaning, *,
      Http3Spec.FrameType.headers, Http3Spec.FrameType.data, Http3Spec.isDefinedFrameType]

#print axioms control_missing_settings
#print axioms control_message_frame
#print axioms message_control_frame
#print axioms misplaced_headers

end Http3Engine.Refinement
