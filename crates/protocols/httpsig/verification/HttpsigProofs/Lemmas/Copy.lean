module

public import HttpsigProofs.Lemmas.Arena
public import FictionetProtoHttpsig.Groups.sf_payload_Writer_copy_loop
import all FictionetProtoHttpsig.Groups.sf_payload_Writer_copy_loop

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

/-- Exact octets of a bounded write and preservation of every other slot. -/
def OutputAt (out result : Slice U8) (start : Nat) (bytes : List U8) : Prop :=
  result.val.length = out.val.length ∧
    ∀ pos, result.val[pos]? = if start ≤ pos ∧ pos < start + bytes.length
      then bytes[pos - start]? else out.val[pos]?

theorem outputAt_empty (out : Slice U8) (start : Nat) : OutputAt out out start [] := by
  simp [OutputAt]

theorem push_output (writer : sf.payload.Writer) (out : Slice U8) (byte : U8)
    (room : writer.at.val < out.val.length) :
    ∃ next result, sf.payload.Writer.push writer out byte = .ok (.Ok (), next, result) ∧
      next.at.val = writer.at.val + 1 ∧ OutputAt out result writer.at.val [byte] := by
  have step := write_byte_capacity writer out byte
  rw [ite_eq_left room] at step
  obtain ⟨next, result, run, cursor, _, len, eq⟩ := step
  refine ⟨next, result, run, cursor, len, ?_⟩
  intro pos
  rw [eq]
  by_cases here : pos = writer.at.val
  · subst pos
    simp [List.getElem?_set_self room]
  · have outside : ¬(writer.at.val ≤ pos ∧ pos < writer.at.val + [byte].length) := by
      simp
      omega
    rw [List.getElem?_set_ne (Ne.symm here), ite_eq_right outside]

theorem outputAt_prepend (out mid result : Slice U8) (start : Nat)
    (head : U8) (tail : List U8)
    (first : OutputAt out mid start [head])
    (follow : OutputAt mid result (start + 1) tail) :
    OutputAt out result start (head :: tail) := by
  refine ⟨follow.1.trans first.1, ?_⟩
  intro pos
  rw [follow.2, first.2]
  by_cases here : pos = start
  · subst pos
    simp
  · by_cases later : start + 1 ≤ pos ∧ pos < start + 1 + tail.length
    · have inside : start ≤ pos ∧ pos < start + (head :: tail).length := by simp; omega
      have offset : pos - start = (pos - (start + 1)) + 1 := by omega
      rw [ite_eq_left later, ite_eq_left inside, offset]
      rfl
    · have outsideFirst : ¬(start ≤ pos ∧ pos < start + [head].length) := by simp; omega
      have outside : ¬(start ≤ pos ∧ pos < start + (head :: tail).length) := by simp; omega
      rw [ite_eq_right later, ite_eq_right outsideFirst, ite_eq_right outside]

theorem outputAt_append (first : OutputAt out mid start left)
    (rest : OutputAt mid result (start + left.length) right) :
    OutputAt out result start (left ++ right) := by
  refine ⟨rest.1.trans first.1, ?_⟩
  intro pos
  rw [rest.2, first.2, List.length_append]
  by_cases inFirst : start ≤ pos ∧ pos < start + left.length
  · have outside : ¬ (start + left.length ≤ pos ∧ pos < start + left.length + right.length) := by omega
    have within : start ≤ pos ∧ pos < start + (left.length + right.length) := by omega
    rw [ite_eq_right outside, ite_eq_left inFirst, ite_eq_left within,
      List.getElem?_append_left (by omega)]
  · by_cases inRest : start + left.length ≤ pos ∧ pos < start + left.length + right.length
    · have within : start ≤ pos ∧ pos < start + (left.length + right.length) := by omega
      rw [ite_eq_left inRest, ite_eq_left within, List.getElem?_append_right (by omega)]
      congr 1
      omega
    · have outside : ¬ (start ≤ pos ∧ pos < start + (left.length + right.length)) := by omega
      rw [ite_eq_right inRest, ite_eq_right inFirst, ite_eq_right outside]

theorem outputAt_zero (out result : Slice U8) (wire : List U8)
    (written : OutputAt out result 0 wire) :
    result.val = wire ++ out.val.drop wire.length := by
  apply List.ext_getElem?
  intro pos
  rw [written.2]
  by_cases inside : pos < wire.length
  · simp [inside, List.getElem?_append_left]
  · rw [List.getElem?_append_right (by omega)]
    simp [inside, List.getElem?_drop, show wire.length + (pos - wire.length) = pos by omega]

end HttpsigInterface
