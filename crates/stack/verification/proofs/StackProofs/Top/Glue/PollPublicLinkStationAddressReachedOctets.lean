import StackProofs.Top.Glue.PollPublicLinkStationAddressReachedModel
import LayerJoin.Contract

/-! # The first fourteen octets of a frame, read off the writers

A writer of a frame takes parts of the buffer, writes them and puts them back. What it puts back at
or after octet 14 leaves the Ethernet header as it was. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace StackGlue.Poll.StationOctets

/-- A part taken from `start` to `stop`, and how it is put back. -/
theorem range_back {out part : Slice U8} {back : Slice U8 → Slice U8} {start stop : Usize}
    (run : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) out
      { start, «end» := stop } = ok (part, back)) :
    start.val ≤ stop.val ∧ stop.val ≤ out.length ∧ part.length = stop.val - start.val ∧
      ∀ t, (back t).val = out.val.setSlice! start.val t.val := by
  rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst] at run
  by_cases inside : start.val ≤ stop.val ∧ stop.val ≤ out.length
  · obtain ⟨_, _, taken, read, write⟩ := Machines.Calls.index_range_mut out start stop inside
    cases Library.ok_inj (taken.symm.trans run)
    refine ⟨inside.1, inside.2, ?_, write⟩
    have fits : stop.val ≤ out.val.length := inside.2
    simp [Slice.length, read, List.slice]
    omega
  · unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut at run
    split at run
    · rename_i fits; exact absurd fits inside
    · simp at run

theorem from_back {out part : Slice U8} {back : Slice U8 → Slice U8} {start : Usize}
    (run : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out
      { start } = ok (part, back)) :
    start.val ≤ out.length ∧ part.length = out.length - start.val ∧
      ∀ t, (back t).val = out.val.setSlice! start.val t.val := by
  rw [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst] at run
  by_cases inside : start.val ≤ out.length
  · obtain ⟨_, taken, write⟩ := Machines.Calls.index_from out start inside
    cases Library.ok_inj (taken.symm.trans run)
    exact ⟨inside, by simp [Slice.length], write⟩
  · unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut at run
    split at run
    · rename_i fits; exact absurd fits inside
    · simp at run

theorem to_back {out part : Slice U8} {back : Slice U8 → Slice U8} {stop : Usize}
    (run : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) out
      { «end» := stop } = ok (part, back)) :
    stop.val ≤ out.length ∧ part.length = stop.val ∧ part.val = out.val.take stop.val ∧
      ∀ t, (back t).val = out.val.setSlice! 0 t.val := by
  rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst] at run
  by_cases inside : stop.val ≤ out.length
  · obtain ⟨_, _, taken, read, write⟩ := Machines.Calls.index_to_mut out stop inside
    cases Library.ok_inj (taken.symm.trans run)
    have fits : stop.val ≤ out.val.length := inside
    simp only [List.slice, List.drop_zero, Nat.sub_zero] at read
    exact ⟨inside, by rw [Slice.length, read, List.length_take, Nat.min_eq_left fits], read, write⟩
  · unfold core.slice.index.SliceIndexRangeToUsizeSlice.index_mut at run
    split at run
    · rename_i fits; exact absurd fits inside
    · simp at run

theorem setSlice_def (s t : List U8) (i : Nat) : s.setSlice! i t =
    s.take i ++ t.take (s.length - i) ++ s.drop (i + min t.length (s.length - i)) := by
  simp only [List.setSlice!]
  congr 2
  rw [List.take_eq_take_iff]; omega

/-- Writing at or after octet 14 keeps the header. -/
theorem take_setSlice {s t : List U8} {i n : Nat} (after : n ≤ i) (long : n ≤ s.length) :
    (s.setSlice! i t).take n = s.take n := by
  rw [setSlice_def, List.append_assoc, List.take_append_of_le_length (by simp; omega), List.take_take,
    Nat.min_eq_left after]

/-- Two frames with the same first fourteen octets have the same source. -/
theorem source_of_take {a b : Slice U8} (same : a.val.take 14 = b.val.take 14) :
    frameSource a = frameSource b := by
  have cut : ∀ s : List U8, (s.drop 6).take 6 = ((s.take 14).drop 6).take 6 := fun s => by
    rw [List.drop_take, List.take_take]; rfl
  unfold frameSource
  rw [cut a.val, cut b.val, same]

theorem header_value : fictionet_layer_link.HEADER.val = 14 := by
  simp [fictionet_layer_link.HEADER]

end StackGlue.Poll.StationOctets
