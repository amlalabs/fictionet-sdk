module

public import FictionetProtoJson.Groups.encode_Writer_copy_loop
public import FictionetProtoJson.Groups.encode_close
public import JsonProofs.Record.Common
public import JsonProofs.Record.Encode.Writer
import all FictionetProtoJson.Groups.Error
import all FictionetProtoJson.Groups.encode_Writer_copy_loop
import all FictionetProtoJson.Groups.encode_close

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result
open fictionet_proto_json

/-- The translated writer enforces both the protocol size and output capacity
before updating a byte. A successful write advances exactly one position. -/
theorem put_room_exact
    (writer : encode.Writer) (byte : U8)
    (limit : writer.position.val < writer.bytes_max.val)
    (room : writer.position.val < writer.output.val.length) :
    ∃ next back, PutRoomResult writer byte next back := by
  have within : ¬ writer.bytes_max ≤ writer.position := by scalar_tac
  have outputRoom : ¬ Slice.len writer.output ≤ writer.position := by scalar_tac
  have nextFits : writer.position.val + 1 ≤ Usize.max := by scalar_tac
  obtain ⟨output, update, outputEq⟩ :=
    ok_value (Slice.update_spec writer.output writer.position byte room)
  obtain ⟨position, increment, positionEq⟩ := ok_value
    (Usize.add_spec (x := writer.position) (y := 1#usize) (by simpa using nextFits))
  refine ⟨{ writer with output, position }, writerRestore writer, ?_⟩
  exact
    { call := by
        simp [encode.Writer.put, within, outputRoom, update, increment]
        rfl
      output := outputEq
      length := by simp [outputEq, Slice.set, Slice.setAtNat]
      position := by simpa using positionEq
      within_max := by
        have : position.val = writer.position.val + 1 := by simpa using positionEq
        change position.val ≤ writer.bytes_max.val
        omega
      bytes_max := rfl
      restore := rfl }

/-- The translated writer enforces both the protocol size and output capacity
before updating a byte. A successful write advances exactly one position. -/
theorem put_room
    (writer : encode.Writer) (byte : U8)
    (limit : writer.position.val < writer.bytes_max.val)
    (room : writer.position.val < writer.output.val.length) :
    ∃ next back, PutRoomResult writer byte next back :=
  put_room_exact writer byte limit room

theorem put_emission (writer : encode.Writer) (byte : U8)
    (limit : writer.position.val < writer.bytes_max.val)
    (room : writer.position.val < writer.output.length) :
    ∃ next, encode.Writer.put writer byte = ok (.Ok (), next, writerRestore writer) ∧
      WriterEmission writer next [byte] := by
  obtain ⟨next, back, spec⟩ := put_room_exact writer byte limit room
  refine ⟨next, ?_, ?_⟩
  · simpa [spec.restore] using spec.call
  · refine
      { position := by simpa using spec.position
        length := spec.length
        maximum := spec.bytes_max
        bytes := ?_ }
    intro offset
    rw [spec.output, Slice.set_val_eq]
    by_cases head : offset = writer.position.val
    · subst offset
      simp [List.getElem?_set_self room]
    · have outside : ¬ (writer.position.val ≤ offset ∧ offset < writer.position.val + 1) := by
        omega
      simp only [List.length_cons, List.length_nil, Nat.zero_add, ite_eq_right outside]
      exact List.getElem?_set_ne (Ne.symm head)

/-- Outcome of `encode.Writer.copy_loop` and `encode.Writer.copy` when the
source span fits the writer's remaining capacity. -/
structure CopyLoopOk (writer current : encode.Writer) (back : encode.Writer → Slice U8)
    (bytes : Slice U8) (start count : Nat) (call : Result (core.result.Result Unit fictionet_proto_json.Error × encode.Writer × (encode.Writer → encode.Writer))) where
  next : encode.Writer
  restore : encode.Writer → encode.Writer
  eval : call = ok (.Ok (), next, restore)
  rangeSpec : CopyRangeResult current next bytes start count
  restoreEq : restore = (fun replacement =>
    { writer with output := back ({ current with output := replacement.output }) })

private theorem copy_loop_exact
    (writer : encode.Writer) (back : encode.Writer → Slice U8) (current : encode.Writer)
    (bytes : Slice U8) (ending index : Usize)
    (ordered : index.val ≤ ending.val) (readable : ending.val ≤ bytes.length)
    (limit : current.position.val + (ending.val - index.val) ≤ current.bytes_max.val)
    (room : current.position.val + (ending.val - index.val) ≤ current.output.length) :
    Nonempty (CopyLoopOk writer current back bytes index.val (ending.val - index.val)
      (encode.Writer.copy_loop writer back current bytes ending index)) := by
  induction rank : ending.val - index.val using Nat.strong_induction_on
      generalizing back current index with
  | h remaining ih =>
    subst remaining
    by_cases atEnd : index = ending
    · subst index
      exact
        ⟨{ next := current
           restore := fun replacement =>
             { writer with output := back ({ current with output := replacement.output }) }
           eval := by rw [encode.Writer.copy_loop]; simp
           rangeSpec :=
             { position := by simp
               length := rfl
               bytes_max := rfl
               copied := by intro offset; simp }
           restoreEq := rfl }⟩
    · have different : index.val ≠ ending.val := fun same => atEnd (UScalar.eq_of_val_eq same)
      have sourceRoom : index.val < bytes.length := by omega
      have outRoom : current.position.val < current.output.length := by omega
      have outLimit : current.position.val < current.bytes_max.val := by omega
      obtain ⟨byte, read, readValue⟩ := ok_value (Slice.index_usize_spec bytes index sourceRoom)
      have readByte : bytes.val[index.val]? = some byte := by
        rw [List.getElem?_eq_getElem sourceRoom, ← readValue]
      obtain ⟨written, putBack, putSpec⟩ := put_room_exact current byte outLimit outRoom
      have sourceFits : index.val + (1#usize).val ≤ Usize.max := by scalar_tac
      obtain ⟨indexNext, increment, nextEq⟩ := ok_value
        (Usize.add_spec (x := index) (y := 1#usize) sourceFits)
      have indexAdvanced : indexNext.val = index.val + 1 := nextEq
      have shorter : ending.val - indexNext.val < ending.val - index.val := by omega
      have nextOrdered : indexNext.val ≤ ending.val := by omega
      have nextLimit :
          written.position.val + (ending.val - indexNext.val) ≤ written.bytes_max.val := by
        rw [putSpec.bytes_max]
        have := putSpec.position
        omega
      have nextRoom :
          written.position.val + (ending.val - indexNext.val) ≤ written.output.length := by
        change written.position.val + (ending.val - indexNext.val) ≤ written.output.val.length
        rw [putSpec.length]
        change written.position.val + (ending.val - indexNext.val) ≤ current.output.length
        have := putSpec.position
        omega
      obtain ⟨step⟩ :=
        ih _ shorter (fun replacement => back ({ current with output := replacement.output }))
          written indexNext nextOrdered nextLimit nextRoom rfl
      refine
        ⟨{ next := step.next
           restore := step.restore
           eval := by
             rw [encode.Writer.copy_loop]
             simpa [atEnd, read, putSpec.call, putSpec.restore, writerRestore,
               core.result.Result.Insts.CoreOpsTry.branch, increment] using step.eval
           rangeSpec := ?_
           restoreEq := step.restoreEq }⟩
      refine
        { position := by have := step.rangeSpec.position; have := putSpec.position; omega
          length := step.rangeSpec.length.trans putSpec.length
          bytes_max := step.rangeSpec.bytes_max.trans putSpec.bytes_max
          copied := ?_ }
      intro offset
      rw [step.rangeSpec.copied offset]
      have advanced := putSpec.position
      by_cases head : offset = current.position.val
      · subst offset
        have afterFirst : ¬ (written.position.val ≤ current.position.val ∧
            current.position.val < written.position.val + (ending.val - indexNext.val)) := by omega
        have inside : current.position.val ≤ current.position.val ∧
            current.position.val < current.position.val + (ending.val - index.val) := by omega
        rw [ite_eq_right afterFirst, ite_eq_left inside, putSpec.output, Slice.set_val_eq,
          List.getElem?_set_self outRoom, Nat.sub_self, Nat.add_zero]
        exact readByte.symm
      · by_cases inside : current.position.val ≤ offset ∧
          offset < current.position.val + (ending.val - index.val)
        · have inTail : written.position.val ≤ offset ∧
              offset < written.position.val + (ending.val - indexNext.val) := by omega
          rw [ite_eq_left inTail, ite_eq_left inside]
          have sourceEq : indexNext.val + (offset - written.position.val) =
              index.val + (offset - current.position.val) := by omega
          rw [sourceEq]
        · have outsideTail : ¬ (written.position.val ≤ offset ∧
              offset < written.position.val + (ending.val - indexNext.val)) := by omega
          rw [ite_eq_right outsideTail, ite_eq_right inside, putSpec.output, Slice.set_val_eq,
            List.getElem?_set_ne (Ne.symm head)]

/-- A readable span that fits both output limits is copied exactly. The
translated mutable-borrow continuation restores the caller's writer metadata. -/
theorem copy_exact (writer : encode.Writer) (bytes : Slice U8) (span : Span)
    (ordered : span.start.val ≤ span.end.val) (readable : span.end.val ≤ bytes.length)
    (limit : writer.position.val + (span.end.val - span.start.val) ≤ writer.bytes_max.val)
    (room : writer.position.val + (span.end.val - span.start.val) ≤ writer.output.length) :
    Nonempty (CopyLoopOk writer writer (fun state => state.output) bytes span.start.val
      (span.end.val - span.start.val) (encode.Writer.copy writer bytes span)) :=
  copy_loop_exact writer (fun state => state.output) writer bytes span.end span.start
    ordered readable limit room

theorem copy_emission (writer : encode.Writer) (input : Slice U8) (span : Span)
    (ordered : span.start.val ≤ span.end.val) (readable : span.end.val ≤ input.length)
    (limit : writer.position.val + (spanBytes input span).length ≤ writer.bytes_max.val)
    (room : writer.position.val + (spanBytes input span).length ≤ writer.output.length) :
    ∃ next, encode.Writer.copy writer input span = ok (.Ok (), next, writerRestore writer) ∧
      WriterEmission writer next (spanBytes input span) := by
  have length := spanBytes_length input span readable
  obtain ⟨copied⟩ := copy_exact writer input span ordered readable (by omega) (by omega)
  refine ⟨copied.next, ?_, ?_⟩
  · have hr : copied.restore = writerRestore writer := copied.restoreEq
    rw [← hr]
    exact copied.eval
  · refine
      { position := by have := copied.rangeSpec.position; omega
        length := copied.rangeSpec.length
        maximum := copied.rangeSpec.bytes_max
        bytes := ?_ }
    intro offset
    rw [copied.rangeSpec.copied offset, length]
    split
    · rename_i inside
      rw [spanBytes, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    · rfl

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
