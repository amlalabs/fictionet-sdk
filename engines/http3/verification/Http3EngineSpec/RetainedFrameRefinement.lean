import Http3EngineSpec.ParsedFieldRefinement
import Http3EngineSpec.RepresentationSource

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
    have actual := parsed_field_frame_refines configuration state id row (.headers sec)
      duplicates excess recover interim encoding declaration message field
      (retainedLimits sec) (retainedBody sec) (by
        intro other same
        cases same
        exact retained_body_parsed sec)
    generalize processFrame c state id row (.headers sec) duplicates excess recover = next at actual ⊢
    cases actual with
    | headers sec meaning => exact .headers sec meaning
  case pushPromise push sec =>
    have actual := parsed_field_frame_refines configuration state id row (.pushPromise push sec)
      duplicates excess recover interim encoding declaration message field
      (retainedLimits sec) (retainedBody sec) (by
        intro other same
        cases same
        exact retained_body_parsed sec)
    generalize processFrame c state id row (.pushPromise push sec) duplicates excess recover = next at actual ⊢
    cases actual with
    | promiseError push sec error code same required => exact .promiseError push sec error code same required
    | promise push sec meaning => exact .promise push sec meaning

#print axioms retained_body_parsed
#print axioms retained_frame_refines

end Http3Engine.Refinement
