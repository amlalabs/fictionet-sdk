import Http3EngineSpec.PendingStateRun
import Http3EngineSpec.DecodedPromiseRefinement
import Http3EngineSpec.PromisePlacementRefinement

namespace Http3Engine.Refinement

open Classical

/-- Processing an already admitted field frame uses its actual representation
body and the saved Required Insert Count and Base. -/
inductive ParsedFieldFrameRefines (limits : Qpack.Limits) (body : Bytes) (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (excess recover interim : Bool) : Frame → Connection → Prop where
  | headers (sec : Section)
      (meaning : DecodedHeadersRefine limits c state id row sec body
        excess recover interim body.length next) :
      ParsedFieldFrameRefines limits body c state id row excess recover interim (.headers sec) next
  | promiseError (push : Nat) (sec : Section) (error : Error) (code : Http3Spec.H3Error)
      (same : error = Error.ofHttpError code)
      (required : ∀ fields, Http3Spec.Err.conn code ∈
        (Http3Spec.decodedMessageFrame (promiseSnapshot c state) (receivingMessageKind c row)
          (receivingMeaning row interim) false .response (promiseWire push body) fields recover).must) :
      ParsedFieldFrameRefines limits body c state id row excess recover interim (.pushPromise push sec)
        (connectionError state error)
  | promise (push : Nat) (sec : Section)
      (meaning : DecodedPromiseRefines limits c state id push row sec
        body body (promiseSnapshot c state)
        (receivingMeaning row interim) excess recover next) :
      ParsedFieldFrameRefines limits body c state id row excess recover interim (.pushPromise push sec) next

theorem parsed_field_frame_refines {c : Config} (configuration : ConfigValid c)
    (state : Connection) (id : Nat) (row : Stream) (frame : Frame)
    (duplicates excess recover interim : Bool) (encoding : EncodingState state)
    (declaration : ReceivedDeclaration row)
    (message : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (field : PendingField frame) (limits : Qpack.Limits) (body : Bytes)
    (parsed : ∀ sec, frame.sec = some sec → Qpack.Interface.readReps limits body = .ok sec.lines) :
    ParsedFieldFrameRefines limits body c state id row excess recover interim frame
      (processFrame c state id row frame duplicates excess recover) := by
  cases frame <;> simp only [PendingField] at field
  case headers sec =>
    have dispatch : processFrame c state id row (.headers sec) duplicates excess recover =
        decodeFrameSection c state id row (.headers sec) sec excess recover := by
      rcases message with request | ⟨push, pushed⟩ <;> simp [processFrame, *]
    rw [dispatch]
    exact ParsedFieldFrameRefines.headers sec (decoded_headers_refines configuration state id row sec
      limits body excess recover interim body.length
      (parsed sec rfl) declaration)
  case pushPromise push sec =>
    have dispatch : processFrame c state id row (.pushPromise push sec) duplicates excess recover =
        if c.role ≠ .client ∨ row.kind ≠ .request ∨ row.tunnel then connectionError state .frameUnexpected
        else if ¬ VarInt push ∨ ¬ (∃ maximum, state.sentMaximumPush = some maximum ∧ push ≤ maximum) then
          connectionError state .id
        else decodeFrameSection c state id row (.pushPromise push sec) sec excess recover := by
      rcases message with request | ⟨p, pushed⟩ <;> simp [processFrame, *]
    rw [dispatch]
    have payload := (promise_wire_parse push body field)
    by_cases wrong : c.role ≠ .client ∨ row.kind ≠ .request ∨ row.tunnel = true
    · rw [ite_eq_left wrong]
      have placement : placementError c state row (.pushPromise push sec) = some .frameUnexpected := by
        rw [promise_placement_shape c state row push sec message]
        rw [ite_eq_left wrong]
      apply ParsedFieldFrameRefines.promiseError push sec .frameUnexpected .frameUnexpected rfl
      intro fields
      obtain ⟨code, same, required⟩ := promise_payload_placement_refines c state row
        (promiseWire push body) push body sec .frameUnexpected fields
        interim recover .response message (congrArg Http3Spec.PayloadCheck.frame payload) placement
      cases code <;> cases same; exact required
    · rw [ite_eq_right wrong]
      by_cases invalid : ¬ VarInt push ∨ ¬ (∃ maximum, state.sentMaximumPush = some maximum ∧ push ≤ maximum)
      · rw [ite_eq_left invalid]
        have placement : placementError c state row (.pushPromise push sec) = some .id := by
          rw [promise_placement_shape c state row push sec message]
          rw [ite_eq_right wrong, ite_eq_left invalid]
        apply ParsedFieldFrameRefines.promiseError push sec .id .idError rfl
        intro fields
        obtain ⟨code, same, required⟩ := promise_payload_placement_refines c state row
          (promiseWire push body) push body sec .id fields interim recover
          .response message (congrArg Http3Spec.PayloadCheck.frame payload) placement
        cases code <;> cases same; exact required
      · rw [ite_eq_right invalid]
        have client : c.role = .client := by tauto
        have granted : ∃ maximum, state.sentMaximumPush = some maximum ∧ push ≤ maximum := by tauto
        have notTunnel : row.tunnel = false := by cases tunnel : row.tunnel <;> simp_all
        exact ParsedFieldFrameRefines.promise push sec (decoded_promise_refines configuration state id push row sec
          limits body body excess recover
          (promiseSnapshot c state) (receivingMeaning row interim) (parsed sec rfl)
          (promise_snapshot_view encoding push) client field granted notTunnel)

#print axioms parsed_field_frame_refines

end Http3Engine.Refinement
