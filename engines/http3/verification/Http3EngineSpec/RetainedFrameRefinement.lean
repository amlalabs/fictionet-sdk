import Http3EngineSpec.PendingStateRun
import Http3EngineSpec.RepresentationSource
import Http3EngineSpec.DecodedPromiseRefinement
import Http3EngineSpec.PromisePlacementRefinement

namespace Http3Engine.Refinement

open Classical

def receivingStream (c : Config) (id : Nat) (row : Stream) (message : Http3Spec.MsgState) :
    Http3Spec.StreamState :=
  match row.kind with
  | .push push => .push push message
  | _ => if c.role = .server then .request id message row.peerAskedRejected else .response message

/-- Resumption reads retained syntax, not a new peer event. These canonical
octets witness its protocol body interpretation; arrival proofs separately
use the actual original octets and frozen RIC/Base. -/
def retainedBody (sec : Section) : Bytes := Qpack.Satisfiable.repsBytes sec.lines

def retainedLimits (sec : Section) : Qpack.Limits :=
  Qpack.Satisfiable.wide (Qpack.Satisfiable.repsLimit sec.lines)

theorem retained_body_parsed (sec : Section) :
    Qpack.Interface.readReps (retainedLimits sec) (retainedBody sec) = .ok sec.lines :=
  Qpack.Satisfiable.reps_read_body sec.lines

inductive RetainedFrameRefines (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (excess recover interim : Bool) : Frame → Connection → Prop where
  | headers (sec : Section)
      (meaning : DecodedHeadersRefine (retainedLimits sec) c state id row sec (retainedBody sec)
        excess recover interim (retainedBody sec).length next) :
      RetainedFrameRefines c state id row excess recover interim (.headers sec) next
  | promiseError (push : Nat) (sec : Section) (error : Error) (code : Http3Spec.H3Error)
      (same : error = Error.ofHttpError code)
      (required : ∀ fields, Http3Spec.Err.conn code ∈
        (Http3Spec.decodedMessageFrame (promiseSnapshot c state) (receivingMessageKind c row)
          (receivingMeaning row interim) false .response (promiseWire push (retainedBody sec)) fields recover).must) :
      RetainedFrameRefines c state id row excess recover interim (.pushPromise push sec)
        (connectionError state error)
  | promise (push : Nat) (sec : Section)
      (meaning : DecodedPromiseRefines (retainedLimits sec) c state id push row sec
        (retainedBody sec) (retainedBody sec) (promiseSnapshot c state)
        (receivingMeaning row interim) excess recover next) :
      RetainedFrameRefines c state id row excess recover interim (.pushPromise push sec) next

theorem retained_frame_refines {c : Config} (configuration : ConfigValid c)
    (state : Connection) (id : Nat) (row : Stream) (frame : Frame)
    (duplicates excess recover interim : Bool) (encoding : EncodingState state)
    (declaration : ReceivedDeclaration row)
    (message : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (field : PendingField frame) :
    RetainedFrameRefines c state id row excess recover interim frame
      (processFrame c state id row frame duplicates excess recover) := by
  cases frame <;> simp only [PendingField] at field
  case headers sec =>
    have dispatch : processFrame c state id row (.headers sec) duplicates excess recover =
        decodeFrameSection c state id row (.headers sec) sec excess recover := by
      rcases message with request | ⟨push, pushed⟩ <;> simp [processFrame, *]
    rw [dispatch]
    exact RetainedFrameRefines.headers sec (decoded_headers_refines configuration state id row sec
      (retainedLimits sec) (retainedBody sec) excess recover interim (retainedBody sec).length
      (retained_body_parsed sec) declaration)
  case pushPromise push sec =>
    have dispatch : processFrame c state id row (.pushPromise push sec) duplicates excess recover =
        if c.role ≠ .client ∨ row.kind ≠ .request ∨ row.tunnel then connectionError state .frameUnexpected
        else if ¬ VarInt push ∨ ¬ (∃ maximum, state.sentMaximumPush = some maximum ∧ push ≤ maximum) then
          connectionError state .id
        else decodeFrameSection c state id row (.pushPromise push sec) sec excess recover := by
      rcases message with request | ⟨p, pushed⟩ <;> simp [processFrame, *]
    rw [dispatch]
    have payload := (promise_wire_parse push (retainedBody sec) field)
    by_cases wrong : c.role ≠ .client ∨ row.kind ≠ .request ∨ row.tunnel = true
    · rw [ite_eq_left wrong]
      have placement : placementError c state row (.pushPromise push sec) = some .frameUnexpected := by
        rw [promise_placement_shape c state row push sec message]
        rw [ite_eq_left wrong]
      apply RetainedFrameRefines.promiseError push sec .frameUnexpected .frameUnexpected rfl
      intro fields
      obtain ⟨code, same, required⟩ := promise_payload_placement_refines c state row
        (promiseWire push (retainedBody sec)) push (retainedBody sec) sec .frameUnexpected fields
        interim recover .response message (congrArg Http3Spec.PayloadCheck.frame payload) placement
      cases code <;> cases same; exact required
    · rw [ite_eq_right wrong]
      by_cases invalid : ¬ VarInt push ∨ ¬ (∃ maximum, state.sentMaximumPush = some maximum ∧ push ≤ maximum)
      · rw [ite_eq_left invalid]
        have placement : placementError c state row (.pushPromise push sec) = some .id := by
          rw [promise_placement_shape c state row push sec message]
          rw [ite_eq_right wrong, ite_eq_left invalid]
        apply RetainedFrameRefines.promiseError push sec .id .idError rfl
        intro fields
        obtain ⟨code, same, required⟩ := promise_payload_placement_refines c state row
          (promiseWire push (retainedBody sec)) push (retainedBody sec) sec .id fields interim recover
          .response message (congrArg Http3Spec.PayloadCheck.frame payload) placement
        cases code <;> cases same; exact required
      · rw [ite_eq_right invalid]
        have client : c.role = .client := by tauto
        have granted : ∃ maximum, state.sentMaximumPush = some maximum ∧ push ≤ maximum := by tauto
        have notTunnel : row.tunnel = false := by cases tunnel : row.tunnel <;> simp_all
        exact RetainedFrameRefines.promise push sec (decoded_promise_refines configuration state id push row sec
          (retainedLimits sec) (retainedBody sec) (retainedBody sec) excess recover
          (promiseSnapshot c state) (receivingMeaning row interim) (retained_body_parsed sec)
          (promise_snapshot_view encoding push) client field granted notTunnel)

#print axioms retained_body_parsed
#print axioms retained_frame_refines

end Http3Engine.Refinement
