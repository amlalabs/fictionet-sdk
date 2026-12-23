import FictionetLayerLink
import Library
import LinkLayer.Record.SameTactic

/-! # `Link::owe`: the parts it changes

`Link::owe` puts a frame on the ring of frames owed when it has room: it
changes the ring and its length, and keeps every other part of the link. The
ring never holds more frames than it has places. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type}

/-- `Link::owe` changes the ring of frames owed and its length alone. -/
theorem owe_keeps_parts (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {owed : Owed} {b : Bool}
    (run : Link.owe mem s owed = ok (b, s')) :
    LinkRecord.Keeps [.owed, .owedLen] s s' := by
  unfold Link.owe at run
  obtain ⟨⟨places, back⟩, -, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  split at run
  · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    frame_same
  · cases Library.ok_inj run
    frame_same

/-- `Link::owe_nd` changes the ring of frames owed and its length alone. -/
theorem owe_nd_keeps_parts (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {out : ndwire.NdOut} {b : Bool}
    (run : discovery.Link.owe_nd mem s out = ok (b, s')) :
    LinkRecord.Keeps [.owed, .owedLen] s s' := by
  unfold discovery.Link.owe_nd at run
  obtain ⟨w, -, run⟩ := Library.bind_ok_inv run
  cases w with
  | true => exact owe_keeps_parts mem (by simpa using run)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    cases Library.ok_inj run
    exact LinkRecord.Keeps.refl _ s

/-- A frame is owed only in a place the ring has. -/
theorem owe_room (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {owed : Owed} {b : Bool}
    (run : Link.owe mem s owed = ok (b, s')) :
    s'.owed_len = s.owed_len ∨ ∃ places back,
      mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut s.owed = ok (places, back) ∧
        s'.owed_len.val ≤ places.len.val := by
  unfold Link.owe at run
  obtain ⟨⟨places, back⟩, read, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  split at run
  · rename_i room
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨len, more, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    refine .inr ⟨places, back, read, ?_⟩
    have room : s.owed_len.val < places.len.val := room
    have := Library.add_val more
    have one : (1#usize : Usize).val = 1 := rfl
    change len.val ≤ places.len.val
    omega
  · cases Library.ok_inj run
    exact .inl rfl

/-- As `owe_room`. -/
theorem owe_nd_room (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {out : ndwire.NdOut} {b : Bool}
    (run : discovery.Link.owe_nd mem s out = ok (b, s')) :
    s'.owed_len = s.owed_len ∨ ∃ places back,
      mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut s.owed = ok (places, back) ∧
        s'.owed_len.val ≤ places.len.val := by
  unfold discovery.Link.owe_nd at run
  obtain ⟨w, -, run⟩ := Library.bind_ok_inv run
  cases w with
  | true => exact owe_room mem (by simpa using run)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    cases Library.ok_inj run
    exact .inl rfl

end LinkEffect
