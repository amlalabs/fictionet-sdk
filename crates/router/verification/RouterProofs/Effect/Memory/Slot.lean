import FictionetRouter.Groups.memory_Slot_begin
import FictionetRouter.Groups.memory_Slot_fill
import FictionetRouter.Groups.memory_Slot_impl_octets
import FictionetRouter.Groups.memory_Slot_octets_mut
import FictionetRouter.Groups.memory_Slot_room
import FictionetRouter.Groups.memory_Slot_set_flow

/-! # Effect lemmas for `memory::Slot`

Totality and frame lemmas for slot metadata initialization, byte slicing,
copying a packet into a slot, reserving room, and rewriting the flow fields. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Memory

private theorem array_index_range_to {T : Type} {N : Usize} (a : Std.Array T N) (len : Usize)
    (h : len.val ≤ N.val) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice T)) a { «end» := len } = ok s ∧
      s.val = a.val.take len.val ∧ s.length = len.val := by
  have hl : len.val ≤ a.to_slice.length := by simp [a.property]; omega
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index, hl, ↓reduceIte, ok.injEq,
    exists_eq_left']
  refine ⟨by simp [Array.to_slice, List.slice], ?_⟩
  simp [Array.to_slice, List.slice, a.property, Nat.min_eq_left h]

private theorem array_index_mut_range_to {T : Type} {N : Usize} (a : Std.Array T N) (len : Usize)
    (h : len.val ≤ N.val) :
    ∃ s back, core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice T)) a { «end» := len } = ok (s, back) ∧
      s.val = a.val.take len.val ∧ s.length = len.val ∧
      ∀ s' : Slice T, s'.length = len.val → (back s').val.take len.val = s'.val := by
  have hl : len.val ≤ a.to_slice.length := by simp [a.property]; omega
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
    hl, ↓reduceIte, bind_tc_ok]
  refine ⟨_, _, rfl, by simp [Array.to_slice, List.slice],
    by simp [Array.to_slice, List.slice, a.property, Nat.min_eq_left h], ?_⟩
  intro s' hs'
  have hs'v : s'.val.length = len.val := hs'
  rw [Array.from_slice_val]
  · simp only [Slice.from_val, Array.val_to_slice, List.setSlice!, List.take_zero, List.nil_append,
      Nat.sub_zero, Nat.zero_add, a.property]
    have hmin : min s'.val.length N.val = len.val := by omega
    rw [hmin, List.take_append_of_le_length (by rw [List.length_take]; omega),
      List.take_take, Nat.min_self, List.take_of_length_le (by omega)]
  · simp only [Slice.from_val, Array.val_to_slice, List.setSlice!, List.take_zero, List.nil_append,
      List.length_append, List.length_take, List.length_drop, Nat.sub_zero, Nat.zero_add, a.property]
    omega

/-- `Slot::begin` sets origin and time, clears `is_silent`, and leaves all other fields unchanged. -/
theorem slot_begin_ok {MTU : Usize} (self : memory.Slot MTU) (origin : rules.Origin)
    (now : fictionet_stack.time.Instant) :
    memory.Slot.begin self origin now = ok { self with origin, time := now, is_silent := false } :=
  rfl

/-- `Slot::octets` succeeds whenever `self.len ≤ MTU` and returns the prefix of `self.octets`. -/
theorem slot_octets_ok {MTU : Usize} (self : memory.Slot MTU) (hlen : self.len.val ≤ MTU.val) :
    ∃ s, memory.Slot.impl.octets self = ok s ∧
      s.val = self.octets.val.take self.len.val ∧ s.length = self.len.val := by
  unfold memory.Slot.impl.octets
  exact array_index_range_to self.octets self.len hlen

/-- `Slot::octets_mut` succeeds whenever `self.len ≤ MTU`, preserving all non-byte fields. -/
theorem slot_octets_mut_ok {MTU : Usize} (self : memory.Slot MTU) (hlen : self.len.val ≤ MTU.val) :
    ∃ s back, memory.Slot.octets_mut self = ok (s, back) ∧
      s.val = self.octets.val.take self.len.val ∧ s.length = self.len.val ∧
      ∀ s' : Slice U8, s'.length = self.len.val →
        (back s').octets.val.take self.len.val = s'.val ∧
        (back s').len = self.len ∧
        (back s').origin = self.origin ∧
        (back s').time = self.time ∧
        (back s').is_silent = self.is_silent ∧
        (back s').held = self.held ∧
        (back s').next = self.next := by
  unfold memory.Slot.octets_mut
  obtain ⟨s, back, hmut, hsv, hsl, hback⟩ := array_index_mut_range_to self.octets self.len hlen
  refine ⟨s, fun s1 => { self with octets := back s1 }, ?_, hsv, hsl, ?_⟩
  · simp only [hmut, Std.bind_ok]; rfl
  · intro s' hs'
    exact ⟨hback s' hs', rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `Slot::room` succeeds whenever `len ≤ MTU`, updating `self.len` to `len`. -/
theorem slot_room_ok {MTU : Usize} (self : memory.Slot MTU) (len : Usize) (hlen : len.val ≤ MTU.val) :
    ∃ s back, memory.Slot.room self len = ok (s, back) ∧
      s.length = len.val ∧
      ∀ s' : Slice U8, s'.length = len.val →
        (back s').octets.val.take len.val = s'.val ∧
        (back s').len = len ∧
        (back s').origin = self.origin ∧
        (back s').time = self.time ∧
        (back s').is_silent = self.is_silent ∧
        (back s').held = self.held ∧
        (back s').next = self.next := by
  unfold memory.Slot.room
  obtain ⟨s, back, hmut, _, hsl, hback⟩ := slot_octets_mut_ok { self with len } hlen
  exact ⟨s, back, hmut, hsl, hback⟩

/-- `Slot::fill` succeeds whenever `octets.length ≤ MTU`, storing `octets` and preserving metadata. -/
theorem slot_fill_ok {MTU : Usize} (self : memory.Slot MTU) (octets : Slice U8)
    (hlen : octets.length ≤ MTU.val) :
    ∃ after, memory.Slot.fill self octets = ok after ∧
      after.len = Slice.len octets ∧
      after.octets.val.take octets.length = octets.val ∧
      after.origin = self.origin ∧
      after.time = self.time ∧
      after.is_silent = self.is_silent ∧
      after.held = self.held ∧
      after.next = self.next := by
  unfold memory.Slot.fill
  obtain ⟨s, back, hmut, _, hsl, hback⟩ :=
    array_index_mut_range_to self.octets (Slice.len octets) (by simpa [Slice.len_val] using hlen)
  have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 s octets = ok octets := by
    simp only [core.slice.Slice.copy_from_slice, Slice.length] at *
    have hlenEq : s.val.length = octets.val.length := by simpa [Slice.len_val] using hsl
    simp [hlenEq]
  refine ⟨{ self with octets := back octets, len := Slice.len octets }, ?_, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hmut, hcopy, Std.bind_ok, Std.uncurry_apply_pair]
  · exact hback octets (by simp)

/-- `Slot::set_flow` succeeds whenever `self.len ≤ MTU` and `flows::write` succeeds on the slice. -/
theorem slot_set_flow_ok {MTU : Usize} (self : memory.Slot MTU) (flow : flows.Flow)
    (hlen : self.len.val ≤ MTU.val)
    (hflow : ∀ s : Slice U8, s.length = self.len.val →
      ∃ r s', flows.write s flow = ok (r, s') ∧ s'.length = s.length) :
    ∃ r after, memory.Slot.set_flow self flow = ok (r, after) ∧
      after.len = self.len ∧
      after.origin = self.origin ∧
      after.time = self.time ∧
      after.is_silent = self.is_silent ∧
      after.held = self.held ∧
      after.next = self.next := by
  unfold memory.Slot.set_flow
  obtain ⟨s, back, hmut, _, hsl, hback⟩ := slot_octets_mut_ok self hlen
  obtain ⟨r, s', hw, hlen'⟩ := hflow s hsl
  have hrest := hback s' (hlen'.trans hsl)
  refine ⟨r, back s', ?_, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1, hrest.2.2.2.2.1,
    hrest.2.2.2.2.2.1, hrest.2.2.2.2.2.2⟩
  simp only [hmut, hw, Std.bind_ok, Std.uncurry_apply_pair]

end RouterProofs.Effect.Memory
