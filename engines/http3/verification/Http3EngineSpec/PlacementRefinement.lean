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

theorem control_reserved_frame (connection : Http3Spec.ConnState) (seen : Bool)
    (raw : Http3Spec.RawFrame) (reserved : Http3Spec.isReservedH2FrameType raw.type = true) :
    Http3Spec.Err.conn .frameUnexpected ∈ (Http3Spec.controlFrame connection seen raw).must := by
  simp [Http3Spec.controlFrame, Http3Spec.checkPayload, reserved]

theorem message_reserved_frame (connection : Http3Spec.ConnState) (kind : Http3Spec.MsgKind)
    (message : Http3Spec.MsgState) (reject : Bool) (make : Http3Spec.MsgState → Http3Spec.StreamState)
    (raw : Http3Spec.RawFrame) (fields : List FieldLine) (recover : Bool)
    (reserved : Http3Spec.isReservedH2FrameType raw.type = true) :
    Http3Spec.Err.conn .frameUnexpected ∈
      (Http3Spec.decodedMessageFrame connection kind message reject make raw fields recover).must := by
  cases kind <;> simp [Http3Spec.decodedMessageFrame, Http3Spec.checkPayload, reserved]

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

/-- Unknown frames have no message effects and need not wait behind a
blocked field section. SETTINGS-first remains a control-stream requirement. -/
theorem receive_unknown_effect (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (kind : Nat) (bytes : Bytes) (duplicates excess recover : Bool)
    (found : state.streams id = some row) (source : FramedSource row) (unknown : UnknownFrame kind) :
    receiveFrame c state id (.unknown kind bytes) duplicates excess recover =
      if row.kind = .control ∧ row.settingsSeen = false then connectionError state .missingSettings
      else { state with unknownBytes := state.unknownBytes + bytes.length } := by
  classical
  obtain ⟨reading, control | request | ⟨push, pushed⟩⟩ := source
  · cases seen : row.settingsSeen <;>
      simp [receiveFrame, found, reading, control, placementError, seen, Frame.sec,
        Frame.unknownType, processFrame, controlFrame, unknown]
  · simp [receiveFrame, found, reading, request, placementError, Frame.sec,
      Frame.unknownType, processFrame, unknown]
  · simp [receiveFrame, found, reading, pushed, placementError, Frame.sec,
      Frame.unknownType, processFrame, unknown]

theorem unknown_control_allowed (connection : Http3Spec.ConnState) (kind : Nat) (bytes : Bytes)
    (unknown : UnknownFrame kind) :
    Http3Spec.Allowed (Http3Spec.controlFrame connection true ⟨kind, bytes⟩) .ok ∧
      (Http3Spec.controlFrame connection true ⟨kind, bytes⟩).next = (connection, .control true) := by
  obtain ⟨_, unassigned, reserved⟩ := unknown
  have types := unassigned
  simp only [Http3Spec.isDefinedFrameType, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at types
  simp [Http3Spec.controlFrame, Http3Spec.checkPayload, reserved, Http3Spec.Allowed,
    Http3Spec.errIf, types]

theorem unknown_message_allowed (connection : Http3Spec.ConnState) (kind : Nat) (bytes : Bytes)
    (messageKind : Http3Spec.MsgKind) (message : Http3Spec.MsgState)
    (make : Http3Spec.MsgState → Http3Spec.StreamState) (unknown : UnknownFrame kind) :
    Http3Spec.Allowed
      (Http3Spec.decodedMessageFrame connection messageKind message false make ⟨kind, bytes⟩ [] false) .ok ∧
    (Http3Spec.decodedMessageFrame connection messageKind message false make ⟨kind, bytes⟩ [] false).next =
      (connection, make message) := by
  obtain ⟨_, unassigned, reserved⟩ := unknown
  have types := unassigned
  simp only [Http3Spec.isDefinedFrameType, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at types
  cases messageKind <;> cases tunnel : message.tunnel <;>
    simp [Http3Spec.decodedMessageFrame, Http3Spec.checkPayload, reserved, Http3Spec.Allowed,
      Http3Spec.errIf, types, Http3Spec.msgFrame, tunnel, unassigned]

/-- Control frames reach exactly the control interpreter. In particular,
misplaced field sections cannot cause QPACK decoding or retention first. -/
theorem receive_control_dispatch (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (frame : Frame) (duplicates excess recover : Bool)
    (found : state.streams id = some row) (reading : row.receivingOpen = true)
    (control : row.kind = .control) :
    receiveFrame c state id frame duplicates excess recover =
      controlFrame c state id row frame duplicates := by
  classical
  cases frame <;> cases seen : row.settingsSeen <;>
    simp [receiveFrame, found, reading, control, placementError, seen, Frame.sec,
      Frame.unknownType, processFrame, controlFrame]
  all_goals split_ifs <;> simp_all

#print axioms control_missing_settings
#print axioms control_message_frame
#print axioms control_reserved_frame
#print axioms message_reserved_frame
#print axioms message_control_frame
#print axioms misplaced_headers
#print axioms receive_unknown_effect
#print axioms unknown_control_allowed
#print axioms unknown_message_allowed
#print axioms receive_control_dispatch

end Http3Engine.Refinement
