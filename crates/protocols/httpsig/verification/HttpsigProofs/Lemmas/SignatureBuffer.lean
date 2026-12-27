module

public import HttpsigProofs.Lemmas.Copy
public import FictionetProtoHttpsig.Groups.signature_append
import all FictionetProtoHttpsig.Groups.signature_append

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private theorem setSlice_output (out : Slice U8) (start : Nat) (bytes : List U8)
    (room : start + bytes.length ≤ out.val.length) :
    OutputAt out (out.setSlice! start bytes) start bytes := by
  refine ⟨by simp, ?_⟩
  intro pos
  rw [Slice.setSlice!_val]
  by_cases inside : start ≤ pos ∧ pos < start + bytes.length
  · rw [ite_eq_left inside, List.setSlice!_getElem?_middle _ _ _ _ (by omega)]
  · rw [ite_eq_right inside]
    apply List.setSlice!_getElem?_same
    omega

/-- Append to the signature base with the exact byte window and cursor update. -/
theorem signature_append_refines (out bytes : Slice U8) (pos : Usize)
    (room : pos.val + bytes.val.length ≤ out.val.length) :
    ∃ after stop, signature.append out pos bytes = .ok (.Ok (), after, stop) ∧
      stop.val = pos.val + bytes.val.length ∧ OutputAt out after pos.val bytes.val := by
  obtain ⟨available, subtract, availableEq⟩ := returns
    (Usize.sub_spec (x := Slice.len out) (y := pos) (by simp; omega))
  have remaining : available.val = out.val.length - pos.val := by simpa using availableEq.1
  have noOverflow : pos.val + (Slice.len bytes).val ≤ Usize.max := by
    simpa using room.trans (Slice.length_ineq out)
  obtain ⟨stop, add, stopEq⟩ := returns (Usize.add_spec (x := pos) (y := Slice.len bytes) noOverflow)
  have stopVal : stop.val = pos.val + bytes.val.length := by simpa using stopEq
  have fits : bytes.val.length ≤ available.val := by omega
  let range : core.ops.range.Range Usize := ⟨pos, stop⟩
  obtain ⟨⟨window, back⟩, openWindow, _, windowLen, restore⟩ :=
    returns (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec range out (by
      change pos.val ≤ stop.val
      omega) (by change stop.val ≤ out.val.length; omega))
  have sameSize : window.length = bytes.length := by
    rw [windowLen]
    change stop.val - pos.val = bytes.val.length
    omega
  obtain ⟨copied, copy, copiedEq⟩ := returns
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 window bytes sameSize)
  rw [copiedEq] at copy
  refine ⟨back bytes, stop, ?_, stopVal, ?_⟩
  · have openRange : core.slice.index.SliceIndexRangeUsizeSlice.index_mut ⟨pos, stop⟩ out =
        .ok (window, back) := openWindow
    simp [signature.append, subtract, fits, add, openRange, copy]
  · rw [restore]
    exact setSlice_output out pos.val bytes.val room

/-- Reflect a zero-based write in the translated mutable suffix back into
    the original output buffer, preserving all bytes preceding the cursor. -/
theorem signature_suffix_output (out suffix after : Slice U8) (pos : Usize)
    (back : Slice U8 → Slice U8) (bytes : List U8)
    (suffixEq : suffix.val = out.val.drop pos.val)
    (restore : ∀ next, (back next).val = out.val.setSlice! pos.val next.val)
    (room : pos.val + bytes.length ≤ out.val.length)
    (write : OutputAt suffix after 0 bytes) :
    OutputAt out (back after) pos.val bytes := by
  have length : after.val.length = out.val.length - pos.val := by
    rw [write.1, suffixEq, List.length_drop]
  refine ⟨?_, ?_⟩
  · rw [restore]
    simp
  · intro index
    rw [restore]
    by_cases earlier : index < pos.val
    · have outside : ¬ (pos.val ≤ index ∧ index < pos.val + bytes.length) := by omega
      rw [ite_eq_right outside, List.setSlice!_getElem?_prefix _ _ _ _ earlier]
    · by_cases later : index < out.val.length
      · have inSlice : pos.val ≤ index ∧ index - pos.val < after.val.length ∧ index < out.val.length := by omega
        rw [List.setSlice!_getElem?_middle _ _ _ _ inSlice, write.2]
        simp only [Nat.zero_le, List.getElem?_drop, zero_add, Nat.sub_zero, true_and, suffixEq]
        have absPos : pos.val + (index - pos.val) = index := by omega
        have inside : index - pos.val < bytes.length ↔
            pos.val ≤ index ∧ index < pos.val + bytes.length := by omega
        simp only [absPos, inside]
      · have outside : ¬ (pos.val ≤ index ∧ index < pos.val + bytes.length) := by omega
        rw [ite_eq_right outside, List.setSlice!_getElem?_suffix _ _ _ _ (by omega)]

end HttpsigInterface
