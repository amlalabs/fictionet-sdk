import IpLayer.Lemmas.Arrive.Answers
import IpLayer.Lemmas.Reassemble.AnyMarkedLoop
import IpLayer.Lemmas.Wire

/-! # What a call may do to the reassembly slots: `SlotsKept`, `SlotsEdited`, `SlotsMove` -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
set_option autoImplicit false

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

section Slots
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- `slots` holds `slot` at `i`. -/
def SlotAt (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (slots : Sl) (i : Nat)
    (slot : reasm.Slot) : Prop :=
  ∃ table, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref slots = ok table ∧
    table.val[i]? = some slot

theorem SlotAt.unique {slots : Sl} {i : Nat} {a b : reasm.Slot} (one : SlotAt mem slots i a)
    (two : SlotAt mem slots i b) : a = b := by
  obtain ⟨s, read, get⟩ := one
  obtain ⟨t, read', get'⟩ := two
  rw [read] at read'; cases Library.ok_inj read'
  rw [get] at get'; exact Option.some.inj get'

/-- `new` times the datagram that `old` did. -/
structure SameLifetime (old new : reasm.Slot) : Prop where
  key : new.key = old.key
  first : new.first = old.first
  timeout : new.timeout_ms = old.timeout_ms
  deadline : new.deadline = old.deadline

theorem SameLifetime.refl (s : reasm.Slot) : SameLifetime s s := ⟨rfl, rfl, rfl, rfl⟩

theorem SameLifetime.trans {a b c : reasm.Slot} (one : SameLifetime a b) (two : SameLifetime b c) :
    SameLifetime a c :=
  ⟨two.key.trans one.key, two.first.trans one.first, two.timeout.trans one.timeout,
    two.deadline.trans one.deadline⟩

/-- `slots` holds a slot in use at `i`. -/
def SlotUsed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (slots : Sl) (i : Nat) : Prop :=
  ∃ slot, SlotAt mem slots i slot ∧ slot.phase ≠ .Free

/-- `slots` holds a slot in use at `i`, for a datagram of `version`. -/
def SlotOf (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (slots : Sl) (i : Nat)
    (version : reasm.Version) : Prop :=
  ∃ slot, SlotAt mem slots i slot ∧ slot.phase ≠ .Free ∧ slot.key.version = version

theorem SlotOf.used {slots : Sl} {i : Nat} {version : reasm.Version} (here : SlotOf mem slots i version) :
    SlotUsed mem slots i :=
  have ⟨slot, read, busy, _⟩ := here
  ⟨slot, read, busy⟩

/-- Every slot times what it did, and none was opened. -/
def SlotsKept (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (before after : Sl) : Prop :=
  ∀ i slot, SlotAt mem after i slot →
    ∃ old, SlotAt mem before i old ∧ SameLifetime old slot ∧ (slot.phase ≠ .Free → old.phase ≠ .Free)

/-- `SlotsKept`, and none was freed. -/
structure SlotsEdited (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (before after : Sl) :
    Prop where
  kept : SlotsKept mem before after
  used : ∀ i, SlotUsed mem before i → SlotUsed mem after i

/-- The timeout of a datagram: `setting` for IPv4, 60 seconds for IPv6 (RFC 8200 4.5). -/
def slotTimeout (setting : U64) : reasm.Version → U64
  | .V4 => setting
  | .V6 => 60000#u64

/-- `slot` was opened between `earliest` and `latest`, with `setting` as the IPv4 timeout. -/
structure OpenedBetween (setting earliest latest : U64) (slot : reasm.Slot) : Prop where
  timeout : slot.timeout_ms = slotTimeout setting slot.key.version
  deadline : slot.deadline.val = min (slot.first.val + slot.timeout_ms.val) U64.max
  after : earliest.val ≤ slot.first.val
  before : slot.first.val ≤ latest.val

theorem OpenedBetween.same {setting e l : U64} {a b : reasm.Slot} (o : OpenedBetween setting e l a)
    (s : SameLifetime a b) : OpenedBetween setting e l b where
  timeout := by rw [s.timeout, s.key]; exact o.timeout
  deadline := by rw [s.deadline, s.first, s.timeout]; exact o.deadline
  after := by rw [s.first]; exact o.after
  before := by rw [s.first]; exact o.before

/-- Every slot in use times what it did, or was opened between `earliest` and `latest`: one for IPv4 only if `opens4`. -/
def SlotsMove (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (setting earliest latest : U64)
    (before after : Sl) (opens4 : Prop := False) : Prop :=
  ∀ i slot, SlotAt mem after i slot → slot.phase ≠ .Free →
    (∃ old, SlotAt mem before i old ∧ old.phase ≠ .Free ∧ SameLifetime old slot) ∨
      (OpenedBetween setting earliest latest slot ∧ (slot.key.version = .V4 → opens4))

theorem SlotsKept.refl (s : Sl) : SlotsKept mem s s := fun _ slot read => ⟨slot, read, .refl _, id⟩

theorem SlotsKept.trans {a b c : Sl} (first : SlotsKept mem a b) (next : SlotsKept mem b c) :
    SlotsKept mem a c := fun i slot read =>
  have ⟨mid, midRead, same, used⟩ := next i slot read
  have ⟨old, oldRead, was, wasUsed⟩ := first i mid midRead
  ⟨old, oldRead, was.trans same, wasUsed ∘ used⟩

theorem SlotsEdited.refl (s : Sl) : SlotsEdited mem s s := ⟨.refl _, fun _ => id⟩

theorem SlotsEdited.trans {a b c : Sl} (first : SlotsEdited mem a b) (next : SlotsEdited mem b c) :
    SlotsEdited mem a c := ⟨first.kept.trans next.kept, fun i u => next.used i (first.used i u)⟩

/-- An edited slot is still for the datagram it was for. -/
theorem SlotsEdited.slotOf {a b : Sl} (edited : SlotsEdited mem a b) {i : Nat} {version : reasm.Version}
    (here : SlotOf mem a i version) : SlotOf mem b i version := by
  obtain ⟨slot, read, busy⟩ := edited.used i here.used
  obtain ⟨old, was, same, -⟩ := edited.kept i slot read
  obtain ⟨live, liveRead, -, known⟩ := here
  cases was.unique liveRead
  exact ⟨slot, read, busy, by rw [same.key, known]⟩

theorem SlotsKept.move {a b : Sl} {opens4 : Prop} (kept : SlotsKept mem a b) (setting e l : U64) :
    SlotsMove mem setting e l a b opens4 := fun i slot read used =>
  have ⟨old, oldRead, same, was⟩ := kept i slot read
  .inl ⟨old, oldRead, was used, same⟩

theorem SlotsMove.imp {setting e l : U64} {a b : Sl} {opens4 brings4 : Prop} (moves : SlotsMove mem setting e l a b opens4)
    (gives : opens4 → brings4) : SlotsMove mem setting e l a b brings4 := fun i slot read used =>
  (moves i slot read used).imp_right (.imp_right (gives ∘ ·))

/-- An IPv4 slot in use after was in use before, or `opens4`. -/
theorem SlotsMove.four {setting e l : U64} {a b : Sl} {opens4 : Prop} (moves : SlotsMove mem setting e l a b opens4)
    {i : Nat} (here : SlotOf mem b i .V4) : SlotOf mem a i .V4 ∨ opens4 := by
  obtain ⟨slot, read, used, four⟩ := here
  rcases moves i slot read used with ⟨old, was, busy, same⟩ | ⟨-, gives⟩
  · exact .inl ⟨old, was, busy, same.key ▸ four⟩
  · exact .inr (gives four)

theorem SlotsMove.trans {setting e l e' l' : U64} {a b c : Sl} {opens4 : Prop} (first : SlotsMove mem setting e l a b opens4)
    (next : SlotsMove mem setting e' l' b c opens4) (le : e.val ≤ e'.val) (le' : l.val ≤ l'.val) :
    SlotsMove mem setting e l' a c opens4 := by
  intro i slot read used
  rcases next i slot read used with ⟨mid, midRead, midUsed, same⟩ | ⟨o, four⟩
  · rcases first i mid midRead midUsed with ⟨old, oldRead, oldUsed, was⟩ | ⟨o, four⟩
    · exact .inl ⟨old, oldRead, oldUsed, was.trans same⟩
    · have o := o.same same
      exact .inr ⟨{ o with before := o.before.trans le' }, same.key ▸ four⟩
  · exact .inr ⟨{ o with after := le.trans o.after }, four⟩

/-- Slot `i` written, no other. -/
structure SlotSet (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (before : Sl) (i : Nat)
    (new : reasm.Slot) (after : Sl) : Prop where
  here : SlotAt mem after i new
  other : ∀ j slot, i ≠ j → (SlotAt mem after j slot ↔ SlotAt mem before j slot)

theorem slot_written (laws : MemLaws mem) {slots : Sl} {table : Slice reasm.Slot}
    {back : Slice reasm.Slot → Sl} {i : Usize} {old : reasm.Slot} {put : reasm.Slot → Slice reasm.Slot}
    (taken : mem.coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut slots = ok (table, back))
    (index : Slice.index_mut_usize table i = ok (old, put)) :
    SlotAt mem slots i.val old ∧ ∀ new, SlotSet mem slots i.val new (back (put new)) := by
  obtain ⟨s, b, law⟩ := laws.lawSl.fields_at slots
  have m := law.mut_eq
  rw [taken] at m
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj m
  have inside : i.val < table.length := by
    unfold Slice.index_mut_usize Slice.index_usize at index
    obtain ⟨_, got, _⟩ := Library.bind_ok_inv index
    split at got
    · simp at got
    · rename_i found; have := (List.getElem?_eq_some_iff.mp found).1; simpa [Slice.length] using this
  obtain ⟨x, bk, w⟩ := IpLayerReassemble.slice_index_mut_ok table i inside
  have e := w.ok_eq
  rw [index] at e
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj e
  have len : i.val < table.val.length := by simpa [Slice.length] using inside
  refine ⟨⟨table, law.ref_eq, by rw [w.x_eq]; exact List.getElem?_eq_getElem len⟩, fun new => ?_⟩
  have read := law.back_ref (put new) (by rw [w.back_eq]; simp [Slice.length, Slice.set])
  have val : (put new).val = table.val.set i.val new := by rw [w.back_eq]; exact Slice.set_val_eq table i new
  refine ⟨⟨_, read, by rw [val, List.getElem?_set_self len]⟩, fun j slot ne => ?_⟩
  constructor
  · rintro ⟨t, r, g⟩
    rw [read] at r; cases Library.ok_inj r
    rw [val, List.getElem?_set_ne ne] at g
    exact ⟨table, law.ref_eq, g⟩
  · rintro ⟨t, r, g⟩
    rw [law.ref_eq] at r; cases Library.ok_inj r
    exact ⟨_, read, by rw [val, List.getElem?_set_ne ne]; exact g⟩

theorem slot_read {slots : Sl} {table : Slice reasm.Slot} {i : Usize} {slot : reasm.Slot}
    (taken : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref slots = ok table)
    (index : Slice.index_usize table i = ok slot) : SlotAt mem slots i.val slot := by
  refine ⟨table, taken, ?_⟩
  unfold Slice.index_usize at index
  split at index
  · simp at index
  · rename_i found
    cases Library.ok_inj index
    simpa using found

theorem SlotSet.kept {before after : Sl} {i : Nat} {old new : reasm.Slot}
    (set : SlotSet mem before i new after) (read : SlotAt mem before i old)
    (same : SameLifetime old new) (used : new.phase ≠ .Free → old.phase ≠ .Free) :
    SlotsKept mem before after := by
  intro j slot get
  by_cases ne : i = j
  · subst ne; cases set.here.unique get; exact ⟨old, read, same, used⟩
  · exact ⟨slot, (set.other j slot ne).mp get, .refl _, id⟩

theorem SlotSet.edited {before after : Sl} {i : Nat} {old new : reasm.Slot}
    (set : SlotSet mem before i new after) (read : SlotAt mem before i old)
    (same : SameLifetime old new) (phase : new.phase = old.phase) : SlotsEdited mem before after := by
  refine ⟨set.kept read same (phase ▸ id), ?_⟩
  rintro j ⟨slot, get, used⟩
  by_cases ne : i = j
  · subst ne; cases read.unique get; exact ⟨new, set.here, phase ▸ used⟩
  · exact ⟨slot, (set.other j slot ne).mpr get, used⟩

/-- A slot borrowed and written back with its times and phase. -/
theorem slot_edited (laws : MemLaws mem) {slots : Sl} {table : Slice reasm.Slot}
    {back : Slice reasm.Slot → Sl} {i : Usize} {old new : reasm.Slot}
    {put : reasm.Slot → Slice reasm.Slot}
    (taken : mem.coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut slots = ok (table, back))
    (index : Slice.index_mut_usize table i = ok (old, put)) (same : SameLifetime old new)
    (phase : new.phase = old.phase) : SlotsEdited mem slots (back (put new)) :=
  have ⟨read, set⟩ := slot_written laws taken index
  (set new).edited read same phase

end Slots

end IpLayerMoves
