module

public import FictionetProtoJson.Groups.encode_Writer_copy_loop
public import JsonProofs.Lemmas.ParserBounds

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result
open fictionet_proto_json

private theorem put_room_exact
    (writer : encode.Writer) (byte : U8)
    (limit : writer.position.val < writer.bytes_max.val)
    (room : writer.position.val < writer.output.val.length) :
    ∃ next back, encode.Writer.put writer byte = ok (.Ok (), next, back) ∧
      next.output = Slice.set writer.output writer.position byte ∧
      next.output.val.length = writer.output.val.length ∧
      next.position.val = writer.position.val + 1 ∧ next.position.val ≤ writer.bytes_max.val ∧
      next.bytes_max = writer.bytes_max ∧ back = (fun replacement =>
        { writer with output := replacement.output }) := by
  have within : ¬ writer.bytes_max ≤ writer.position := by scalar_tac
  have outputRoom : ¬ Slice.len writer.output ≤ writer.position := by scalar_tac
  have nextFits : writer.position.val + 1 ≤ Usize.max := by scalar_tac
  obtain ⟨output, update, outputEq⟩ :=
    ok_value (Slice.update_spec writer.output writer.position byte room)
  obtain ⟨position, increment, positionEq⟩ := ok_value
    (Usize.add_spec (x := writer.position) (y := 1#usize) (by simpa using nextFits))
  refine ⟨{writer with output, position}, fun next => {writer with output := next.output},
    ?_, outputEq, ?_, ?_, ?_, rfl, rfl⟩
  · simp [encode.Writer.put, within, outputRoom, update, increment]
  · simp [outputEq, Slice.set, Slice.setAtNat]
  · simpa using positionEq
  · have : position.val = writer.position.val + 1 := by simpa using positionEq
    change position.val ≤ writer.bytes_max.val
    omega

/-- The translated writer enforces both the protocol size and output capacity
before updating a byte. A successful write advances exactly one position. -/
theorem put_room
    (writer : encode.Writer) (byte : U8)
    (limit : writer.position.val < writer.bytes_max.val)
    (room : writer.position.val < writer.output.val.length) :
    ∃ next back, encode.Writer.put writer byte = ok (.Ok (), next, back) ∧
      next.output = Slice.set writer.output writer.position byte ∧
      next.output.val.length = writer.output.val.length ∧
      next.position.val = writer.position.val + 1 ∧ next.position.val ≤ writer.bytes_max.val := by
  obtain ⟨next, back, result, output, length, position, within, _, _⟩ :=
    put_room_exact writer byte limit room
  exact ⟨next, back, result, output, length, position, within⟩

/-- The destination range contains the selected source bytes and every other
destination byte retains its original value. -/
def CopiedBytes (before after bytes : Slice U8) (destination source count : Nat) : Prop :=
  ∀ offset, after.val[offset]? =
    if destination ≤ offset ∧ offset < destination + count then
      bytes.val[source + (offset - destination)]?
    else before.val[offset]?

private theorem copy_loop_exact
    (writer : encode.Writer) (back : encode.Writer → Slice U8) (current : encode.Writer)
    (bytes : Slice U8) (ending index : Usize)
    (ordered : index.val ≤ ending.val) (readable : ending.val ≤ bytes.length)
    (limit : current.position.val + (ending.val - index.val) ≤ current.bytes_max.val)
    (room : current.position.val + (ending.val - index.val) ≤ current.output.length) :
    ∃ next restore, encode.Writer.copy_loop writer back current bytes ending index =
        ok (.Ok (), next, restore) ∧
      next.position.val = current.position.val + (ending.val - index.val) ∧
      next.output.length = current.output.length ∧ next.bytes_max = current.bytes_max ∧
      CopiedBytes current.output next.output bytes current.position.val index.val
        (ending.val - index.val) ∧
      restore = (fun replacement =>
        { writer with output := back ({ current with output := replacement.output }) }) := by
  induction rank : ending.val - index.val using Nat.strong_induction_on
      generalizing back current index with
  | h remaining ih =>
    subst remaining
    by_cases atEnd : index = ending
    · subst index
      refine ⟨current, _, ?_, by simp, rfl, rfl, ?_, rfl⟩
      · rw [encode.Writer.copy_loop]
        simp
      · intro offset
        simp
    · have different : index.val ≠ ending.val := fun same => atEnd (UScalar.eq_of_val_eq same)
      have sourceRoom : index.val < bytes.length := by omega
      have outRoom : current.position.val < current.output.length := by omega
      have outLimit : current.position.val < current.bytes_max.val := by omega
      obtain ⟨byte, read, readValue⟩ := ok_value (Slice.index_usize_spec bytes index sourceRoom)
      have readByte : bytes.val[index.val]? = some byte := by
        rw [List.getElem?_eq_getElem sourceRoom, ← readValue]
      obtain ⟨written, putBack, put, outputEq, lengthEq, advanced, _, sameLimit, putBackEq⟩ :=
        put_room_exact current byte outLimit outRoom
      have sourceFits : index.val + (1#usize).val ≤ Usize.max := by scalar_tac
      obtain ⟨indexNext, increment, nextEq⟩ := ok_value
        (Usize.add_spec (x := index) (y := 1#usize) sourceFits)
      have indexAdvanced : indexNext.val = index.val + 1 := nextEq
      have shorter : ending.val - indexNext.val < ending.val - index.val := by omega
      have nextOrdered : indexNext.val ≤ ending.val := by omega
      have nextLimit :
          written.position.val + (ending.val - indexNext.val) ≤ written.bytes_max.val := by
        rw [sameLimit]
        omega
      have nextRoom :
          written.position.val + (ending.val - indexNext.val) ≤ written.output.length := by
        change written.position.val + (ending.val - indexNext.val) ≤ written.output.val.length
        rw [lengthEq]
        change written.position.val + (ending.val - indexNext.val) ≤ current.output.length
        omega
      obtain ⟨next, restore, loop, positionEq, nextLength, nextBytesMax, copied, restoreEq⟩ :=
        ih _ shorter (fun replacement => back ({ current with output := replacement.output }))
          written indexNext nextOrdered nextLimit nextRoom rfl
      refine ⟨next, restore, ?_, by omega, nextLength.trans lengthEq,
        nextBytesMax.trans sameLimit, ?_, ?_⟩
      · rw [encode.Writer.copy_loop]
        simpa [atEnd, read, put, putBackEq, core.result.Result.Insts.CoreOpsTry.branch,
          increment] using loop
      · intro offset
        rw [copied offset]
        by_cases head : offset = current.position.val
        · subst offset
          have afterFirst : ¬ (written.position.val ≤ current.position.val ∧
              current.position.val < written.position.val + (ending.val - indexNext.val)) := by omega
          have inside : current.position.val ≤ current.position.val ∧
              current.position.val < current.position.val + (ending.val - index.val) := by omega
          rw [ite_eq_right afterFirst, ite_eq_left inside, outputEq, Slice.set_val_eq,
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
            rw [ite_eq_right outsideTail, ite_eq_right inside, outputEq, Slice.set_val_eq,
              List.getElem?_set_ne (Ne.symm head)]
      · exact restoreEq

/-- A readable span that fits both output limits is copied exactly. The
translated mutable-borrow continuation restores the caller's writer metadata. -/
theorem copy_exact (writer : encode.Writer) (bytes : Slice U8) (span : Span)
    (ordered : span.start.val ≤ span.end.val) (readable : span.end.val ≤ bytes.length)
    (limit : writer.position.val + (span.end.val - span.start.val) ≤ writer.bytes_max.val)
    (room : writer.position.val + (span.end.val - span.start.val) ≤ writer.output.length) :
    ∃ next restore, encode.Writer.copy writer bytes span = ok (.Ok (), next, restore) ∧
      next.position.val = writer.position.val + (span.end.val - span.start.val) ∧
      next.output.length = writer.output.length ∧ next.bytes_max = writer.bytes_max ∧
      CopiedBytes writer.output next.output bytes writer.position.val span.start.val
        (span.end.val - span.start.val) ∧
      restore = (fun replacement => { writer with output := replacement.output }) := by
  exact copy_loop_exact writer (fun state => state.output) writer bytes span.end span.start
    ordered readable limit room

end JsonProtoSpec.Runtime
