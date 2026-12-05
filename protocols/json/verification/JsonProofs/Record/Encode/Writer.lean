module

public import FictionetProtoJson.Groups.Error
public import FictionetProtoJson.Groups.Kind

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result
open fictionet_proto_json

/-- The destination range contains the selected source bytes and every other
destination byte retains its original value. -/
def CopiedBytes (before after bytes : Slice U8) (destination source count : Nat) : Prop :=
  ∀ offset, after.val[offset]? =
    if destination ≤ offset ∧ offset < destination + count then
      bytes.val[source + (offset - destination)]?
    else before.val[offset]?

/-- The mutable-borrow continuation for a writer restores the caller's
position and limit while retaining the replacement output slice. -/
def writerRestore (writer replacement : encode.Writer) : encode.Writer :=
  { writer with output := replacement.output }

/-- Exact state after a single-byte write succeeds within both output limits. -/
structure PutRoomResult (writer : encode.Writer) (byte : U8) (next : encode.Writer)
    (back : encode.Writer → encode.Writer) : Prop where
  call : encode.Writer.put writer byte = ok (.Ok (), next, back)
  output : next.output = Slice.set writer.output writer.position byte
  length : next.output.val.length = writer.output.val.length
  position : next.position.val = writer.position.val + 1
  within_max : next.position.val ≤ writer.bytes_max.val
  bytes_max : next.bytes_max = writer.bytes_max
  restore : back = writerRestore writer

/-- Exact state after copying a contiguous source range into a writer. -/
structure CopyRangeResult (before next : encode.Writer) (bytes : Slice U8)
    (source count : Nat) : Prop where
  position : next.position.val = before.position.val + count
  length : next.output.length = before.output.length
  bytes_max : next.bytes_max = before.bytes_max
  copied : CopiedBytes before.output next.output bytes before.position.val source count

/-- A successful emission advances by the payload length and replaces exactly
the corresponding section of a fixed-size output buffer. -/
structure WriterEmission (before after : encode.Writer) (payload : List U8) : Prop where
  position : after.position.val = before.position.val + payload.length
  length : after.output.length = before.output.length
  maximum : after.bytes_max = before.bytes_max
  bytes : ∀ offset, after.output.val[offset]? =
    if before.position.val ≤ offset ∧ offset < before.position.val + payload.length then
      payload[offset - before.position.val]?
    else before.output.val[offset]?

theorem WriterEmission.empty (writer : encode.Writer) : WriterEmission writer writer [] where
  position := by simp
  length := rfl
  maximum := rfl
  bytes := fun offset => by simp

theorem WriterEmission.append {before middle after : encode.Writer} {left right : List U8}
    (first : WriterEmission before middle left) (second : WriterEmission middle after right) :
    WriterEmission before after (left ++ right) := by
  have firstPosition := first.position
  have firstLength := first.length
  have firstLimit := first.maximum
  have firstBytes := first.bytes
  have secondPosition := second.position
  have secondLength := second.length
  have secondLimit := second.maximum
  have secondBytes := second.bytes
  refine
    { position := by simp [List.length_append, firstPosition, secondPosition, Nat.add_assoc]
      length := secondLength.trans firstLength
      maximum := secondLimit.trans firstLimit
      bytes := ?_ }
  intro offset
  rw [secondBytes, firstBytes, firstPosition, List.length_append]
  by_cases inLeft : before.position.val ≤ offset ∧ offset < before.position.val + left.length
  · have outsideRight : ¬ (before.position.val + left.length ≤ offset ∧
        offset < before.position.val + left.length + right.length) := by omega
    have inside : before.position.val ≤ offset ∧
        offset < before.position.val + (left.length + right.length) := by omega
    rw [ite_eq_right outsideRight, ite_eq_left inLeft, ite_eq_left inside, List.getElem?_append_left (by omega)]
  · by_cases inRight : before.position.val + left.length ≤ offset ∧
        offset < before.position.val + left.length + right.length
    · have inside : before.position.val ≤ offset ∧
          offset < before.position.val + (left.length + right.length) := by omega
      rw [ite_eq_left inRight, ite_eq_left inside, List.getElem?_append_right (by omega)]
      congr 1
      omega
    · have outside : ¬ (before.position.val ≤ offset ∧
          offset < before.position.val + (left.length + right.length)) := by omega
      rw [ite_eq_right inRight, ite_eq_right inLeft, ite_eq_right outside]

/-- A writer operation has an exact payload whenever that payload fits. -/
def Emits (call : encode.Writer → Result (core.result.Result Unit fictionet_proto_json.Error × encode.Writer ×
    (encode.Writer → encode.Writer))) (payload : List U8) : Prop :=
  ∀ writer : encode.Writer,
    writer.position.val + payload.length ≤ writer.bytes_max.val →
    writer.position.val + payload.length ≤ writer.output.length →
    ∃ next, call writer = ok (.Ok (), next, writerRestore writer) ∧
      WriterEmission writer next payload

/-- The selected bytes of a readable source span, in source order. -/
def spanBytes (input : Slice U8) (span : Span) : List U8 :=
  (input.val.drop span.start.val).take (span.end.val - span.start.val)

theorem spanBytes_length (input : Slice U8) (span : Span)
    (readable : span.end.val ≤ input.length) :
    (spanBytes input span).length = span.end.val - span.start.val := by
  change span.end.val ≤ input.val.length at readable
  simp only [spanBytes, List.length_take, List.length_drop]
  exact Nat.min_eq_left (by omega)

/-- Only containers emit a delimiter when the traversal leaves the node. -/
def closeBytes : Kind → List U8
  | .Object => [125#u8]
  | .Array => [93#u8]
  | _ => []

end JsonProtoSpec.Runtime
