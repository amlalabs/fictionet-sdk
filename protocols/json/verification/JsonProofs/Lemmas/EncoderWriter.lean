module

public import FictionetProtoJson.Groups.encode_close
public import JsonProofs.Lemmas.EncodeRefinement

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result
open fictionet_proto_json

/-- A successful emission advances by the payload length and replaces exactly
the corresponding section of a fixed-size output buffer. -/
def WriterEmission (before after : encode.Writer) (payload : List U8) : Prop :=
  after.position.val = before.position.val + payload.length ∧
  after.output.length = before.output.length ∧ after.bytes_max = before.bytes_max ∧
  ∀ offset, after.output.val[offset]? =
    if before.position.val ≤ offset ∧ offset < before.position.val + payload.length then
      payload[offset - before.position.val]?
    else before.output.val[offset]?

theorem WriterEmission.empty (writer : encode.Writer) : WriterEmission writer writer [] := by
  refine ⟨by simp, rfl, rfl, ?_⟩
  intro offset
  simp

theorem WriterEmission.append {before middle after : encode.Writer} {left right : List U8}
    (first : WriterEmission before middle left) (second : WriterEmission middle after right) :
    WriterEmission before after (left ++ right) := by
  obtain ⟨firstPosition, firstLength, firstLimit, firstBytes⟩ := first
  obtain ⟨secondPosition, secondLength, secondLimit, secondBytes⟩ := second
  refine ⟨by simp [List.length_append, firstPosition, secondPosition, Nat.add_assoc],
    secondLength.trans firstLength, secondLimit.trans firstLimit, ?_⟩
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

/-- The mutable-borrow continuation for a writer restores the caller's
position and limit while retaining the replacement output slice. -/
def writerRestore (writer replacement : encode.Writer) : encode.Writer :=
  { writer with output := replacement.output }

/-- A writer operation has an exact payload whenever that payload fits. -/
def Emits (call : encode.Writer → Result (core.result.Result Unit fictionet_proto_json.Error × encode.Writer ×
    (encode.Writer → encode.Writer))) (payload : List U8) : Prop :=
  ∀ writer : encode.Writer,
    writer.position.val + payload.length ≤ writer.bytes_max.val →
    writer.position.val + payload.length ≤ writer.output.length →
    ∃ next, call writer = ok (.Ok (), next, writerRestore writer) ∧
      WriterEmission writer next payload

theorem put_emission (writer : encode.Writer) (byte : U8)
    (limit : writer.position.val < writer.bytes_max.val)
    (room : writer.position.val < writer.output.length) :
    ∃ next, encode.Writer.put writer byte = ok (.Ok (), next, writerRestore writer) ∧
      WriterEmission writer next [byte] := by
  have within : ¬ writer.bytes_max ≤ writer.position := by scalar_tac
  have outputRoom : ¬ Slice.len writer.output ≤ writer.position := by scalar_tac
  have nextFits : writer.position.val + 1 ≤ Usize.max := by scalar_tac
  obtain ⟨output, update, outputEq⟩ :=
    ok_value (Slice.update_spec writer.output writer.position byte room)
  obtain ⟨position, increment, positionEq⟩ := ok_value
    (Usize.add_spec (x := writer.position) (y := 1#usize) (by simpa using nextFits))
  refine ⟨{writer with output, position}, ?_, ?_⟩
  · simp [encode.Writer.put, within, outputRoom, update, increment]
    rfl
  · refine ⟨by simpa using positionEq, ?_, rfl, ?_⟩
    · simp [outputEq, Slice.set, Slice.setAtNat]
    · intro offset
      change output.val[offset]? = _
      rw [outputEq, Slice.set_val_eq]
      by_cases head : offset = writer.position.val
      · subst offset
        simp [List.getElem?_set_self room]
      · have outside : ¬ (writer.position.val ≤ offset ∧ offset < writer.position.val + 1) := by
          omega
        simp only [List.length_cons, List.length_nil, Nat.zero_add, ite_eq_right outside]
        exact List.getElem?_set_ne (Ne.symm head)

/-- The selected bytes of a readable source span, in source order. -/
def spanBytes (input : Slice U8) (span : Span) : List U8 :=
  (input.val.drop span.start.val).take (span.end.val - span.start.val)

theorem spanBytes_length (input : Slice U8) (span : Span)
    (readable : span.end.val ≤ input.length) :
    (spanBytes input span).length = span.end.val - span.start.val := by
  change span.end.val ≤ input.val.length at readable
  simp only [spanBytes, List.length_take, List.length_drop]
  exact Nat.min_eq_left (by omega)

theorem copy_emission (writer : encode.Writer) (input : Slice U8) (span : Span)
    (ordered : span.start.val ≤ span.end.val) (readable : span.end.val ≤ input.length)
    (limit : writer.position.val + (spanBytes input span).length ≤ writer.bytes_max.val)
    (room : writer.position.val + (spanBytes input span).length ≤ writer.output.length) :
    ∃ next, encode.Writer.copy writer input span = ok (.Ok (), next, writerRestore writer) ∧
      WriterEmission writer next (spanBytes input span) := by
  have length := spanBytes_length input span readable
  obtain ⟨next, back, performed, position, outputLength, maximum, bytes, restore⟩ :=
    copy_exact writer input span ordered readable (by omega) (by omega)
  refine ⟨next, ?_, by omega, outputLength, maximum, ?_⟩
  · rw [performed, restore]
    rfl
  intro offset
  rw [bytes offset, length]
  split
  · rename_i inside
    rw [spanBytes, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  · rfl

/-- Only containers emit a delimiter when the traversal leaves the node. -/
def closeBytes : Kind → List U8
  | .Object => [125#u8]
  | .Array => [93#u8]
  | _ => []

theorem close_emission (writer : encode.Writer) (kind : Kind)
    (limit : writer.position.val + (closeBytes kind).length ≤ writer.bytes_max.val)
    (room : writer.position.val + (closeBytes kind).length ≤ writer.output.length) :
    ∃ next, encode.close kind writer = ok (.Ok (), next, writerRestore writer) ∧
      WriterEmission writer next (closeBytes kind) := by
  cases kind <;> simp only [closeBytes] at limit room ⊢
  case Object | Array =>
    obtain ⟨next, put, emit⟩ := put_emission writer _ (by simpa using limit) (by simpa using room)
    exact ⟨next, by simp [encode.close, put, writerRestore]; rfl, emit⟩
  all_goals exact ⟨writer, rfl, WriterEmission.empty writer⟩

end JsonProtoSpec.Runtime
