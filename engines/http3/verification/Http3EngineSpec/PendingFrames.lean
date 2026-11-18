import Http3EngineSpec.PendingStateControl
import Http3EngineSpec.UnknownInput

namespace Http3Engine.Refinement

open Classical
variable {c : Config}

def FramePushBound : Frame → Prop
  | .pushPromise push _ => VarInt push
  | _ => True

theorem decoded_frame_push_bound (limits : Qpack.Limits) (c : Config) (state : Connection)
    (row : Stream) (raw : Http3Spec.RawFrame) (frame : Frame)
    (parsed : decodePeerFrame limits c state row raw = .ok frame) : FramePushBound frame := by
  cases frame <;> try trivial
  case pushPromise push sec =>
    obtain ⟨bytes, payload⟩ := decoded_frame_payload limits c state row raw (.pushPromise push sec) parsed
    exact (promise_payload_clean payload).2

theorem retained_frame_shape (state : Connection) (id : Nat) (row : Stream) (frame : Frame)
    (found : state.streams id = some row) (wire : FramePushBound frame)
    (ready : FrameReady state id frame)
    (placed : ¬ ∃ error, placementError c state row frame = some error)
    (retained : frame.unknownType = false ∧ (row.pending ≠ [] ∨ ¬ PushReady state row ∨
      ∃ sec, frame.sec = some sec ∧ state.qpack.decoding.insertCount < sec.required) ∧
      (row.kind = .request ∨ ∃ push, row.kind = .push push)) :
    row.pending = [] ∧ PendingField frame := by
  cases frame with
  | headers sec => exact ⟨ready row found, trivial⟩
  | pushPromise push sec => exact ⟨ready row found, wire⟩
  | data bytes =>
    obtain ⟨empty, pushReady⟩ := ready row found
    simp [Frame.sec, empty, pushReady] at retained
  | unknown kind bytes => simp [Frame.unknownType] at retained
  | settings settings | cancelPush push | goaway bound | maxPushId push =>
    have message := retained.2.2
    exfalso
    apply placed
    refine ⟨.frameUnexpected, ?_⟩
    rcases message with request | ⟨push, pushed⟩ <;> simp [placementError, *]

theorem PendingState.decodeFrameSection {state : Connection} (valid : PendingState state)
    (id : Nat) (row : Stream) (frame : Frame) (sec : Section)
    (excess repair : Bool) (routing : PendingRow row) :
    PendingState (Http3Engine.decodeFrameSection c state id row frame sec excess repair) := by
  unfold Http3Engine.decodeFrameSection
  split
  · exact valid
  · exact valid.oversizedHeaders id row
  · split
    · exact valid
    · have acknowledged : PendingState (if sec.required = 0 then state else
          { state with qpack := { state.qpack with feedback := state.qpack.feedback ++ [(.sectionAck id, sec.required)] } }) := by
        split <;> exact valid
      dsimp only
      cases frame with
      | headers fieldSection => exact acknowledged.messageHeaders id row _ repair routing
      | pushPromise pid fieldSection => exact acknowledged.promiseFields id pid _ repair
      | data _ | settings _ | cancelPush _ | goaway _ | maxPushId _ | unknown _ _ => exact valid

theorem PendingState.processFrame {state : Connection} (valid : PendingState state)
    (id : Nat) (row : Stream) (frame : Frame) (duplicates excess repair : Bool)
    (routing : PendingRow row) :
    PendingState (Http3Engine.processFrame c state id row frame duplicates excess repair) := by
  unfold Http3Engine.processFrame
  cases kind : row.kind
  case control => exact valid.controlFrame id row frame duplicates routing
  case request | push =>
    cases frame with
    | unknown kind bytes =>
      dsimp only
      split <;> first | exact valid | exact receiveUnknown_preserves _ _ _ valid (valid.connectionError _)
    | data bytes => exact valid.messageData id row bytes routing
    | headers sec => exact valid.decodeFrameSection id row (.headers sec) sec excess repair routing
    | pushPromise pid sec =>
      dsimp only
      split
      · exact valid
      · split
        · exact valid
        · exact valid.decodeFrameSection id row (.pushPromise pid sec) sec excess repair routing
    | cancelPush _ | settings _ | goaway _ | maxPushId _ => exact valid
  case «prefix» | pushPrefix | encoder | decoder | ignored => exact valid

theorem PendingState.receiveFrame {state : Connection} (valid : PendingState state)
    (id : Nat) (frame : Frame) (duplicates excess repair : Bool)
    (wire : FramePushBound frame) (ready : FrameReady state id frame) :
    PendingState (Http3Engine.receiveFrame c state id frame duplicates excess repair) := by
  unfold Http3Engine.receiveFrame
  split
  · exact valid
  · rename_i row found
    have routing := valid id row found
    split
    · exact valid
    · rename_i reading
      have live : row.receivingOpen = true := by simpa using reading
      split
      · exact valid
      · split
        · exact valid
        · rename_i placed
          split
          · exact valid
          · split
            · exact valid.oversizedHeaders id row
            · split
              · rename_i retained
                have shape := retained_frame_shape state id row frame found wire ready placed retained
                have pending : PendingRow { row with pending := row.pending ++ [.frame frame] } := by
                  rw [shape.1, List.nil_append]
                  exact PendingRow.install row _ (.frame frame shape.2) live retained.2.2
                dsimp only
                split
                · exact valid.connectionError _
                exact valid.putStream id _ pending
              · exact valid.processFrame id row frame duplicates excess repair routing

#print axioms decoded_frame_push_bound
#print axioms retained_frame_shape
#print axioms PendingState.receiveFrame

end Http3Engine.Refinement
