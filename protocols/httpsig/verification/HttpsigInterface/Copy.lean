module

public import HttpsigInterface
public import FictionetProtoHttpsig.Groups.sf_payload_Writer_copy_loop

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private theorem copy_loop_suffix (base : Usize) (bytes : Slice U8) (fuel : Nat) :
    ∀ (out : Slice U8) (index : Usize),
      base.val + bytes.val.length ≤ out.val.length →
      index.val ≤ bytes.val.length →
      bytes.val.length - index.val = fuel →
      ∃ result, sf.payload.Writer.copy_loop base out bytes index = .ok result ∧
        result.val.length = out.val.length ∧
        ∀ pos : Nat, result.val[pos]? =
          if base.val + index.val ≤ pos ∧ pos < base.val + bytes.val.length then
            bytes.val[pos - base.val]?
          else out.val[pos]? := by
  induction fuel with
  | zero =>
    intro out index _ valid remaining
    have stop : ¬ index < Slice.len bytes := by
      simpa using (show ¬ index.val < bytes.val.length by omega)
    rw [sf.payload.Writer.copy_loop]
    refine ⟨out, by simp [stop], rfl, ?_⟩
    intro pos
    have outside : ¬ (base.val + index.val ≤ pos ∧ pos < base.val + bytes.val.length) := by omega
    simp [outside]
  | succ fuel ih =>
    intro out index room _ remaining
    have bound : index.val < bytes.val.length := by omega
    have indexIn : index < Slice.len bytes := by simpa using bound
    have bytesMax := Slice.length_ineq bytes
    have outMax := Slice.length_ineq out
    have here : base.val + index.val < out.val.length := by omega
    obtain ⟨value, read, valueEq⟩ := returns (Slice.index_usize_spec bytes index bound)
    obtain ⟨position, addOffset, positionEq⟩ := returns
      (Usize.add_spec (x := base) (y := index) (by omega))
    obtain ⟨written, update, writtenEq⟩ := returns
      (Slice.update_spec out position value (by change position.val < out.val.length; omega))
    obtain ⟨next, increment, nextEq⟩ := returns
      (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    have nextVal : next.val = index.val + 1 := nextEq
    have changed : written.val = out.val.set position.val value := by simp [writtenEq]
    have lengthEq : written.val.length = out.val.length := by simp [changed]
    obtain ⟨result, copyRest, sameLength, restEq⟩ :=
      ih written next (by omega) (by omega) (by omega)
    rw [sf.payload.Writer.copy_loop]
    refine ⟨result, ?_, sameLength.trans lengthEq, ?_⟩
    · simp [indexIn, read, addOffset, update, increment, copyRest, bind_ok]
    · intro pos
      rw [restEq pos]
      by_cases later : base.val + next.val ≤ pos ∧ pos < base.val + bytes.val.length
      · have inside : base.val + index.val ≤ pos ∧ pos < base.val + bytes.val.length := by omega
        simp [later, inside]
      · by_cases thisByte : pos = position.val
        · subst pos
          have inside : base.val + index.val ≤ position.val ∧
              position.val < base.val + bytes.val.length := by omega
          have stored : written.val[position.val]? = some value := by
            rw [changed, List.getElem?_set_self (by omega)]
          have offset : position.val - base.val = index.val := by omega
          simp [inside, stored, offset, List.getElem?_eq_getElem bound, valueEq]
        · have outside : ¬ (base.val + index.val ≤ pos ∧ pos < base.val + bytes.val.length) :=
            by omega
          simp [later, outside, changed, List.getElem?_set_ne (Ne.symm thisByte)]

/-- The translated bulk writer copies exactly the source bytes into the next
    slots, preserves every other slot and the output slice length, and either
    advances by the source length or refuses before a write. -/
theorem copy_capacity (writer : sf.payload.Writer) (out bytes : Slice U8)
    (valid : writer.at.val ≤ out.val.length) :
    if writer.at.val + bytes.val.length ≤ out.val.length then
      ∃ next result,
        sf.payload.Writer.copy writer out bytes = .ok (.Ok (), next, result) ∧
        next.at.val = writer.at.val + bytes.val.length ∧ next.at.val ≤ out.val.length ∧
        result.val.length = out.val.length ∧
        ∀ pos : Nat, result.val[pos]? =
          if writer.at.val ≤ pos ∧ pos < writer.at.val + bytes.val.length then
            bytes.val[pos - writer.at.val]?
          else out.val[pos]?
    else sf.payload.Writer.copy writer out bytes = .ok (.Err .Capacity, writer, out) := by
  obtain ⟨roomLeft, available, roomEq⟩ := returns
    (Usize.sub_spec (x := Slice.len out) (y := writer.at) (by simpa))
  have remaining : roomLeft.val = out.val.length - writer.at.val := by simpa using roomEq.1
  by_cases room : writer.at.val + bytes.val.length ≤ out.val.length
  · have fits : ¬ Slice.len bytes > roomLeft := by
      simpa using (show ¬ roomLeft.val < bytes.val.length by omega)
    have outMax := Slice.length_ineq out
    obtain ⟨stop, advanced, stopEq⟩ := returns
      (Usize.add_spec (x := writer.at) (y := Slice.len bytes) (by simpa using room.trans outMax))
    have nextVal : stop.val = writer.at.val + bytes.val.length := by simpa using stopEq
    obtain ⟨result, copied, lengthEq, selection⟩ :=
      copy_loop_suffix writer.at bytes bytes.val.length out 0#usize room (by scalar_tac)
        (by simp)
    rw [ite_eq_left room]
    refine ⟨⟨stop⟩, result, ?_, nextVal, ?_, lengthEq, ?_⟩
    · simp only [sf.payload.Writer.copy, available, bind_ok, ite_eq_right fits, copied, advanced]
    · change stop.val ≤ out.val.length
      omega
    · simpa using selection
  · have short : Slice.len bytes > roomLeft := by
      simpa using (show roomLeft.val < bytes.val.length by omega)
    rw [ite_eq_right room]
    simp only [sf.payload.Writer.copy, available, bind_ok, ite_eq_left short]

end HttpsigInterface
