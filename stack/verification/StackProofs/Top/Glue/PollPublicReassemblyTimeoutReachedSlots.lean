import StackProofs.Top.Glue.PollPublicReassemblyTimeoutReachedModel

/-! # What the reassembly table's own calls do to the times of its slots

Every call but `open` keeps each slot's key, first clock, timeout and deadline, and puts no free
slot in use. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

abbrev StackSlots := Std.Array reasm.Slot 4#usize

/-- Each slot of `after` times what it did in `before`, and none came into use. -/
def SlotsKept (before after : StackSlots) : Prop :=
  ∀ (i : Nat) (slot : reasm.Slot), after.val[i]? = some slot →
    ∃ old, before.val[i]? = some old ∧ SameLifetime old slot ∧ (slot.phase ≠ .Free → old.phase ≠ .Free)

def SlotUsed (slots : StackSlots) (i : Nat) : Prop :=
  ∃ slot, slots.val[i]? = some slot ∧ slot.phase ≠ .Free

/-- `SlotsKept`, and the slots in use stay in use. -/
structure SlotsEdited (before after : StackSlots) : Prop where
  kept : SlotsKept before after
  used : ∀ i, SlotUsed before i → SlotUsed after i

/-- Each slot in use after times what it did, or was opened under `setting` between the clocks. -/
def SlotsTimed (setting earliest latest : U64) (before after : StackSlots) : Prop :=
  ∀ (i : Nat) (slot : reasm.Slot), after.val[i]? = some slot → slot.phase ≠ .Free →
    (∃ old, before.val[i]? = some old ∧ old.phase ≠ .Free ∧ SameLifetime old slot) ∨
      OpenedLifetime setting earliest latest slot

theorem SlotsKept.refl (slots : StackSlots) : SlotsKept slots slots :=
  fun _ slot read => ⟨slot, read, ⟨rfl, rfl, rfl, rfl⟩, id⟩

theorem SlotsKept.trans {a b c : StackSlots} (first : SlotsKept a b) (next : SlotsKept b c) :
    SlotsKept a c := by
  intro i slot read
  obtain ⟨mid, midRead, same, used⟩ := next i slot read
  obtain ⟨old, oldRead, was, wasUsed⟩ := first i mid midRead
  exact ⟨old, oldRead, ⟨same.key.trans was.key, same.first.trans was.first,
    same.timeout.trans was.timeout, same.deadline.trans was.deadline⟩, wasUsed ∘ used⟩

theorem SlotsEdited.refl (slots : StackSlots) : SlotsEdited slots slots := ⟨.refl _, fun _ => id⟩

theorem SlotsEdited.trans {a b c : StackSlots} (first : SlotsEdited a b) (next : SlotsEdited b c) :
    SlotsEdited a c :=
  ⟨first.kept.trans next.kept, fun i used => next.used i (first.used i used)⟩

theorem SlotsKept.timed {a b : StackSlots} (kept : SlotsKept a b) (setting earliest latest : U64) :
    SlotsTimed setting earliest latest a b := fun i slot read used =>
  have ⟨old, oldRead, same, was⟩ := kept i slot read
  .inl ⟨old, oldRead, was used, same⟩

theorem SlotsTimed.then_kept {setting earliest latest : U64} {a b c : StackSlots}
    (first : SlotsTimed setting earliest latest a b) (next : SlotsKept b c) :
    SlotsTimed setting earliest latest a c := by
  intro i slot read used
  obtain ⟨mid, midRead, same, midUsed⟩ := next i slot read
  rcases first i mid midRead (midUsed used) with ⟨old, oldRead, oldUsed, was⟩ | opened
  · exact .inl ⟨old, oldRead, oldUsed, same.key.trans was.key, same.first.trans was.first,
      same.timeout.trans was.timeout, same.deadline.trans was.deadline⟩
  · refine .inr ⟨?_, ?_, ?_, ?_⟩
    · rw [same.timeout, same.key]; exact opened.timeout
    · rw [same.deadline, same.first, same.timeout]; exact opened.deadline
    · rw [same.first]; exact opened.after
    · rw [same.first]; exact opened.before

theorem SlotsKept.then_timed {setting earliest latest : U64} {a b c : StackSlots}
    (first : SlotsKept a b) (next : SlotsTimed setting earliest latest b c) :
    SlotsTimed setting earliest latest a c := by
  intro i slot read used
  rcases next i slot read used with ⟨mid, midRead, midUsed, same⟩ | opened
  · obtain ⟨old, oldRead, was, wasUsed⟩ := first i mid midRead
    exact .inl ⟨old, oldRead, wasUsed midUsed, same.key.trans was.key, same.first.trans was.first,
      same.timeout.trans was.timeout, same.deadline.trans was.deadline⟩
  · exact .inr opened

/-- A borrowed slot read and written back. -/
theorem slot_written {slots : StackSlots} {borrowed : Slice reasm.Slot} {back : Slice reasm.Slot → StackSlots}
    {i : Usize} {old : reasm.Slot} {put : reasm.Slot → Slice reasm.Slot}
    (taken : Array.Insts.CoreConvertAsMutSlice.as_mut slots = ok (borrowed, back))
    (index : Slice.index_mut_usize borrowed i = ok (old, put)) :
    slots.val[i.val]? = some old ∧ ∀ new, (back (put new)).val = slots.val.set i.val new := by
  rw [LinkLayerState.array_as_mut_eq] at taken
  cases Library.ok_inj taken
  exact (LinkLayerResCap.slice_index_mut_ok_bounds slots i old put index).2

theorem slotsKept_of_set {before after : StackSlots} {i : Nat} {old new : reasm.Slot}
    (read : before.val[i]? = some old) (written : after.val = before.val.set i new)
    (same : SameLifetime old new) (used : new.phase ≠ .Free → old.phase ≠ .Free) :
    SlotsKept before after := by
  intro j slot get
  rw [written] at get
  by_cases here : i = j
  · subst here
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1] at get
    cases get
    exact ⟨old, read, same, used⟩
  · rw [List.getElem?_set_ne here] at get
    exact ⟨slot, get, ⟨rfl, rfl, rfl, rfl⟩, id⟩

theorem slotUsed_of_set {before after : StackSlots} {i : Nat} {old new : reasm.Slot}
    (read : before.val[i]? = some old) (written : after.val = before.val.set i new)
    (used : new.phase ≠ .Free) : SlotUsed after i :=
  ⟨new, by rw [written, List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1], used⟩

theorem slotsEdited_of_set {before after : StackSlots} {i : Nat} {old new : reasm.Slot}
    (read : before.val[i]? = some old) (written : after.val = before.val.set i new)
    (same : SameLifetime old new) (phase : new.phase = old.phase) : SlotsEdited before after := by
  refine ⟨slotsKept_of_set read written same (phase ▸ id), ?_⟩
  rintro j ⟨slot, get, used⟩
  by_cases here : i = j
  · subst here
    rw [read] at get; cases get
    exact slotUsed_of_set read written (phase ▸ used)
  · exact ⟨slot, by rw [written, List.getElem?_set_ne here]; exact get, used⟩

/-- Closes a goal on a slot written with the same times and phase. -/
local macro "edited" taken:ident index:ident : tactic =>
  `(tactic| exact slotsEdited_of_set (slot_written $taken $index).1 ((slot_written $taken $index).2 _)
      ⟨rfl, rfl, rfl, rfl⟩ rfl)

theorem reassembly_recount_slots {r after : StackReasm R MB}
    (ran : reasm.Reassembly.recount (ipMem R MB) r = ok after) : after.slots = r.slots := by
  unfold reasm.Reassembly.recount at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran; rfl

theorem reassembly_free_slots {r after : StackReasm R MB} {i : Usize}
    (ran : reasm.Reassembly.free (ipMem R MB) r i = ok after) : SlotsKept r.slots after.slots := by
  unfold reasm.Reassembly.free at ran
  iterate 3 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _⟩, taken, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨⟨_, _⟩, index, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  rw [reassembly_recount_slots ran]
  exact slotsKept_of_set (slot_written taken index).1 ((slot_written taken index).2 _)
    ⟨rfl, rfl, rfl, rfl⟩ (fun used => absurd rfl used)

theorem reassembly_release_slots {r after : StackReasm R MB}
    (ran : reasm.Reassembly.release (ipMem R MB) r = ok after) : SlotsKept r.slots after.slots := by
  unfold reasm.Reassembly.release at ran
  split at ran
  · cases Library.ok_inj ran; exact .refl _
  · exact reassembly_free_slots (r := { r with holding := r.count }) ran

theorem reassembly_abandon_slots {r after : StackReasm R MB} {i : Usize} (used : SlotUsed r.slots i.val)
    (ran : reasm.Reassembly.abandon (ipMem R MB) r i = ok after) : SlotsKept r.slots after.slots := by
  unfold reasm.Reassembly.abandon at ran
  obtain ⟨⟨_, _⟩, taken, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨⟨old, _⟩, index, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  cases Library.ok_inj ran
  obtain ⟨slot, read, live⟩ := used
  have same := (slot_written taken index).1
  rw [read] at same; cases same
  exact slotsKept_of_set read ((slot_written taken index).2 _) ⟨rfl, rfl, rfl, rfl⟩ fun _ => live

/-- Holding slot `i` lets the slot held before go. -/
theorem reassembly_hold_slots {r after : StackReasm R MB} {i : Usize} (used : SlotUsed r.slots i.val)
    (ran : reasm.Reassembly.hold (ipMem R MB) r i = ok after) : SlotsKept r.slots after.slots := by
  unfold reasm.Reassembly.hold at ran
  obtain ⟨mid, release, ran⟩ := Library.bind_ok_inv ran
  have first : SlotsKept r.slots mid.slots := by
    split at release
    · exact reassembly_release_slots release
    · cases Library.ok_inj release; exact .refl _
  obtain ⟨⟨_, _⟩, taken, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨⟨old, put⟩, index, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  rw [reassembly_recount_slots ran]
  obtain ⟨read, written⟩ := slot_written taken index
  intro j slot get
  by_cases here : i.val = j
  · subst here
    rw [written, List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1] at get
    cases get
    obtain ⟨was, wasRead, same, _⟩ := first i.val old read
    obtain ⟨live, liveRead, liveUsed⟩ := used
    rw [wasRead] at liveRead; cases liveRead
    exact ⟨was, wasRead, ⟨same.key, same.first, same.timeout, same.deadline⟩, fun _ => liveUsed⟩
  · rw [written, List.getElem?_set_ne here] at get
    exact first j slot get

theorem reassembly_ends_slots {r after : StackReasm R MB} {i last : Usize} {more b : Bool}
    (ran : reasm.Reassembly.ends (ipMem R MB) r i last more = ok (b, after)) :
    SlotsEdited r.slots after.slots := by
  unfold reasm.Reassembly.ends at ran
  obtain ⟨⟨_, _⟩, taken, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨⟨_, _⟩, index, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  split at ran
  · cases (Library.ok_pair_inj ran).2; edited taken index
  · split at ran
    · cases (Library.ok_pair_inj ran).2; edited taken index
    · split at ran <;> (cases (Library.ok_pair_inj ran).2; edited taken index)

theorem reassembly_mark_ecn_slots {r after : StackReasm R MB} {i : Usize} {code : U8} {b : Bool}
    (ran : reasm.Reassembly.mark_ecn (ipMem R MB) r i code = ok (b, after)) :
    SlotsEdited r.slots after.slots := by
  unfold reasm.Reassembly.mark_ecn at ran
  obtain ⟨⟨_, _⟩, taken, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨⟨_, _⟩, index, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  iterate 4 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  cases (Library.ok_pair_inj ran).2
  edited taken index

theorem reassembly_keep_headers_slots {r after : StackReasm R MB} {i : Usize} {headers : Slice U8}
    (ran : reasm.Reassembly.keep_headers (ipMem R MB) r i headers = ok after) :
    SlotsEdited r.slots after.slots := by
  unfold reasm.Reassembly.keep_headers at ran
  iterate 3 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _⟩, taken, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨⟨_, _⟩, index, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  cases Library.ok_inj ran
  edited taken index

theorem reassembly_place_slots {r after : StackReasm R MB} {i start : Usize} {data : Slice U8}
    {overlaps : reasm.Overlaps} {p : reasm.Placed}
    (ran : reasm.Reassembly.place (ipMem R MB) r i start data overlaps = ok (p, after)) :
    SlotsEdited r.slots after.slots := by
  unfold reasm.Reassembly.place at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · obtain ⟨⟨_, _⟩, taken, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    obtain ⟨⟨_, _⟩, index, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    split at ran <;> (cases (Library.ok_pair_inj ran).2; edited taken index)
  · iterate 5 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨b, _, ran⟩ := Library.bind_ok_inv ran
    split at ran
    · iterate 4 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      split at ran
      · cases (Library.ok_pair_inj ran).2; exact .refl _
      · iterate 3 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
        simp only [Std.uncurry_apply_pair] at ran
        obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
        simp only [Std.uncurry_apply_pair] at ran
        obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
        iterate 2
          obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
          simp only [Std.uncurry_apply_pair] at ran
        obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨⟨_, _⟩, taken, ran⟩ := Library.bind_ok_inv ran
        simp only [Std.uncurry_apply_pair] at ran
        obtain ⟨⟨_, _⟩, index, ran⟩ := Library.bind_ok_inv ran
        simp only [Std.uncurry_apply_pair] at ran
        split at ran <;> (cases (Library.ok_pair_inj ran).2; edited taken index)
    · iterate 3 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      iterate 2 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨⟨_, _⟩, taken, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      obtain ⟨⟨_, _⟩, index, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      split at ran <;> (cases (Library.ok_pair_inj ran).2; edited taken index)

theorem reassembly_place_ipv4_slots {r after : StackReasm R MB} {i start last : Usize} {data : Slice U8}
    {p : reasm.Placed}
    (ran : reasm.Reassembly.place_ipv4 (ipMem R MB) r i start last data = ok (p, after)) :
    SlotsEdited r.slots after.slots := by
  unfold reasm.Reassembly.place_ipv4 at ran
  split at ran
  · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    split at ran
    · cases (Library.ok_pair_inj ran).2; exact .refl _
    · exact reassembly_place_slots ran
  · exact reassembly_place_slots ran

theorem reassembly_unit_mut_slots {r : StackReasm R MB} {i : Usize} {unit : Slice U8}
    {back : Slice U8 → StackReasm R MB}
    (ran : reasm.Reassembly.unit_mut (ipMem R MB) r i = ok (unit, back)) (new : Slice U8) :
    (back new).slots = r.slots := by
  unfold reasm.Reassembly.unit_mut at ran
  iterate 4 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  iterate 3 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  cases (Library.ok_pair_inj ran).2; rfl

/-- A slot read through the borrowed table. -/
theorem slot_read {slots : StackSlots} {borrowed : Slice reasm.Slot} {i : Usize} {slot : reasm.Slot}
    (taken : Array.Insts.CoreConvertAsRefSlice.as_ref slots = ok borrowed)
    (index : Slice.index_usize borrowed i = ok slot) : slots.val[i.val]? = some slot := by
  rw [LinkLayerState.array_as_ref_eq] at taken
  cases Library.ok_inj taken
  unfold Slice.index_usize at index
  split at index
  · simp at index
  · rename_i found
    cases Library.ok_inj index
    simpa [Array.to_slice] using found

/-- Expiry reads the slot's own first clock and timeout, never the setting. -/
theorem reassembly_expired_iff {r : StackReasm R MB} {i : Usize} {now : U64} {b : Bool}
    {slot : reasm.Slot} (read : r.slots.val[i.val]? = some slot)
    (ran : reasm.Reassembly.expired (ipMem R MB) r i now = ok b) :
    b = true ↔ (slot.phase = .Gathering ∨ slot.phase = .Abandoned) ∧ slot.first.val ≤ now.val ∧
      slot.first.val + slot.timeout_ms.val ≤ now.val := by
  unfold reasm.Reassembly.expired at ran
  obtain ⟨_, taken, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨got, index, ran⟩ := Library.bind_ok_inv ran
  have same := slot_read taken index
  rw [read] at same
  cases same
  obtain ⟨used, phase, ran⟩ := Library.bind_ok_inv ran
  have usedIff : used = true ↔ slot.phase = .Gathering ∨ slot.phase = .Abandoned := by
    cases h : slot.phase <;> rw [h] at phase <;> cases Library.ok_inj phase <;> simp
  split at ran
  · rename_i both
    simp only [Bool.and_eq_true, decide_eq_true_eq] at both
    obtain ⟨gap, minus, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    have first : slot.first.val ≤ now.val := both.2
    obtain ⟨_, exact_, value⟩ := Library.ok_of_spec (U64.sub_spec (x := now) (y := slot.first) first)
    cases Library.ok_inj (exact_.symm.trans minus)
    simp only [ge_iff_le, decide_eq_true_eq]
    constructor
    · intro reached
      have : slot.timeout_ms.val ≤ gap.val := reached
      exact ⟨usedIff.mp both.1, first, by omega⟩
    · rintro ⟨_, _, reached⟩
      show slot.timeout_ms.val ≤ gap.val
      omega
  · rename_i neither
    cases Library.ok_inj ran
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at neither
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro live first
    exact absurd first (neither (usedIff.mpr live))

end StackGlue.Poll
