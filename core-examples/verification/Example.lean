module
public import FictionetCoreExamples
public import Stack
public import ExampleSpec
public import InPlace
@[expose] public section

/-! `stack_refines` applied twice, to a stack of three layers of small
machines translated with the crate (`core-examples/src/stack.rs`), with the
specs in `ExampleSpec.lean`. Main has no real engines yet, so these stand
in. Each machine reads the item its neighbor shows where that item sits
and then has the neighbor drop it. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines.Example

/-- The translated `Evens` as a two-way machine. -/
abbrev evens : Layer fictionet_core_examples.stack.Evens U8 U8 U8 U8 where
  below := fictionet_core_examples.stack.Evens.Insts.Fictionet_coreSMUpU8
  above := fictionet_core_examples.stack.Evens.Insts.Fictionet_coreSMDownU8
  up := fictionet_core_examples.stack.Evens.Insts.Fictionet_coreSourceUpU8
  down := fictionet_core_examples.stack.Evens.Insts.Fictionet_coreSourceDownU8
  roomBelow := fictionet_core_examples.stack.Evens.Insts.Fictionet_coreRoomUpU8
  roomAbove := fictionet_core_examples.stack.Evens.Insts.Fictionet_coreRoomDownU8
  holdsUp := fictionet_core_examples.stack.Evens.Insts.Fictionet_coreHoldsUpU8
  holdsDown := fictionet_core_examples.stack.Evens.Insts.Fictionet_coreHoldsDownU8
  wake := fictionet_core_examples.stack.Evens.Insts.Fictionet_coreWake

/-- The translated `Slot` as a two-way machine. -/
abbrev slot : Layer fictionet_core_examples.stack.Slot U8 U8 U8 U8 where
  below := fictionet_core_examples.stack.Slot.Insts.Fictionet_coreSMUpU8
  above := fictionet_core_examples.stack.Slot.Insts.Fictionet_coreSMDownU8
  up := fictionet_core_examples.stack.Slot.Insts.Fictionet_coreSourceUpU8
  down := fictionet_core_examples.stack.Slot.Insts.Fictionet_coreSourceDownU8
  roomBelow := fictionet_core_examples.stack.Slot.Insts.Fictionet_coreRoomUpU8
  roomAbove := fictionet_core_examples.stack.Slot.Insts.Fictionet_coreRoomDownU8
  holdsUp := fictionet_core_examples.stack.Slot.Insts.Fictionet_coreHoldsUpU8
  holdsDown := fictionet_core_examples.stack.Slot.Insts.Fictionet_coreHoldsDownU8
  wake := fictionet_core_examples.stack.Slot.Insts.Fictionet_coreWake

/-- An `Evens` against its spec state: the same two places. -/
def evensR (s : fictionet_core_examples.stack.Evens) (a : Held) : Prop := s.up = a.up ∧ s.down = a.down

/-- A `Slot` against its spec state: the same two places. -/
def slotR (s : fictionet_core_examples.stack.Slot) (a : Held) : Prop := s.up = a.up ∧ s.down = a.down

/-- A place read as empty. -/
theorem is_none_spec (o : Option U8) : core.option.Option.is_none o = true ↔ o = none := by
  cases o <;> simp [core.option.Option.is_none]

/-- A place read as full. -/
theorem is_some_spec (o : Option U8) : core.option.Option.is_some o = true ↔ o ≠ none := by
  cases o <;> simp [core.option.Option.is_some]

/-! ## `Evens` -/

theorem evens_below_spec :
    StepRefines evens.below evensSpec.takeBelow evensSpec.roomBelow evensSpec.wake
      evensSpec.Inv evensR := by
  intro I B src O Rs hs now s a i b r _ hi
  cases e : s.up with
  | some x =>
    refine ⟨none, s, i, [], a, b, ?_, Gives.nil _, hi, Or.inl ⟨rfl, by simp, rfl⟩, r,
      fun fit => ?_, fun _ => rfl⟩
    · simp [fictionet_core_examples.stack.Evens.Insts.Fictionet_coreSMUpU8.step, e]
    · have full : a.up = some x := r.1 ▸ e
      obtain ⟨_, room⟩ := hs.fits_room hi fit
      cases full.symm.trans room
  | none =>
    obtain ⟨o, i', b', eo, ed, g, hi'⟩ := hs.shows hi
    cases o with
    | none =>
      refine ⟨none, s, i, [], a, b, ?_, Gives.nil _, hi,
        Or.inl ⟨rfl, by simp, rfl⟩, r, fun fit => absurd fit.1 (O.none_same g).1,
        fun _ => rfl⟩
      simp [fictionet_core_examples.stack.Evens.Insts.Fictionet_coreSMUpU8.step, e, eo]
    | some x =>
      have ha : a.up = none := by rw [← r.1]; exact e
      by_cases ev : even x
      · have bit : (x &&& 1#u8) = 0#u8 := ev
        refine ⟨some now, { s with up := some x }, i', [x], _, b', ?_,
          Gives.some g (Gives.nil _), hi', Or.inr ⟨x, rfl, by simp, ha, rfl⟩,
          ⟨by simp [ev], r.2⟩, fun _ => by simp, fun ne => absurd rfl ne⟩
        simp [fictionet_core_examples.stack.Evens.Insts.Fictionet_coreSMUpU8.step, e, eo, ed, lift, bit]
      · have bit : ¬ (x &&& 1#u8) = 0#u8 := ev
        refine ⟨some now, s, i', [x], _, b', ?_,
          Gives.some g (Gives.nil _), hi', Or.inr ⟨x, rfl, by simp, ha, rfl⟩,
          ⟨by simp [ev, e], r.2⟩, fun _ => by simp, fun ne => absurd rfl ne⟩
        simp [fictionet_core_examples.stack.Evens.Insts.Fictionet_coreSMUpU8.step, e, eo, ed, lift, bit]

theorem evens_above_spec :
    StepRefines evens.above evensSpec.takeAbove evensSpec.roomAbove evensSpec.wake
      evensSpec.Inv evensR := by
  intro I B src O Rs hs now s a i b r _ hi
  cases e : s.down with
  | some x =>
    refine ⟨none, s, i, [], a, b, ?_, Gives.nil _, hi, Or.inl ⟨rfl, by simp, rfl⟩, r,
      fun fit => ?_, fun _ => rfl⟩
    · simp [fictionet_core_examples.stack.Evens.Insts.Fictionet_coreSMDownU8.step, e]
    · have full : a.down = some x := r.2 ▸ e
      obtain ⟨_, room⟩ := hs.fits_room hi fit
      cases full.symm.trans room
  | none =>
    obtain ⟨o, i', b', eo, ed, g, hi'⟩ := hs.shows hi
    cases o with
    | none =>
      refine ⟨none, s, i, [], a, b, ?_, Gives.nil _, hi,
        Or.inl ⟨rfl, by simp, rfl⟩, r, fun fit => absurd fit.1 (O.none_same g).1,
        fun _ => rfl⟩
      simp [fictionet_core_examples.stack.Evens.Insts.Fictionet_coreSMDownU8.step, e, eo]
    | some x =>
      have ha : a.down = none := by rw [← r.2]; exact e
      refine ⟨some now, { s with down := some x }, i', [x], _, b', ?_,
        Gives.some g (Gives.nil _), hi', Or.inr ⟨x, rfl, by simp, ha, rfl⟩, ⟨r.1, rfl⟩,
        fun _ => by simp, fun ne => absurd rfl ne⟩
      simp [fictionet_core_examples.stack.Evens.Insts.Fictionet_coreSMDownU8.step, e, eo, ed]

/-- A pull gives the byte in the place and empties it. -/
theorem evens_up_next (s : fictionet_core_examples.stack.Evens) :
    evens.up.next s = ok (s.up, { s with up := none }) := rfl

/-- `front` shows the byte `next` gives, and `discard` empties the place as
`next` does. -/
theorem evens_up_in_place : InPlace evens.up := by
  intro s
  refine ⟨s.up, { s with up := none }, ?_, rfl, rfl⟩
  show fictionet_core_examples.stack.Evens.Insts.Fictionet_coreSourceUpU8.front s = ok s.up
  unfold fictionet_core_examples.stack.Evens.Insts.Fictionet_coreSourceUpU8.front
  cases s.up <;> rfl

theorem evens_up_spec : SourceRefines evens.up evensSpec.up evensR := by
  refine ⟨?_, ready_default rfl rfl, evens_up_in_place.front _⟩
  intro s a r
  exact ⟨s.up, { s with up := none }, _, rfl, ⟨r.1, rfl⟩, rfl, r.2⟩

/-- A pull gives the byte in the place and empties it. -/
theorem evens_down_next (s : fictionet_core_examples.stack.Evens) :
    evens.down.next s = ok (s.down, { s with down := none }) := rfl

/-- `front` shows the byte `next` gives, and `discard` empties the place as
`next` does. -/
theorem evens_down_in_place : InPlace evens.down := by
  intro s
  refine ⟨s.down, { s with down := none }, ?_, rfl, rfl⟩
  show fictionet_core_examples.stack.Evens.Insts.Fictionet_coreSourceDownU8.front s = ok s.down
  unfold fictionet_core_examples.stack.Evens.Insts.Fictionet_coreSourceDownU8.front
  cases s.down <;> rfl

theorem evens_down_spec : SourceRefines evens.down evensSpec.down evensR := by
  refine ⟨?_, ready_default rfl rfl, evens_down_in_place.front _⟩
  intro s a r
  exact ⟨s.down, { s with down := none }, _, rfl, ⟨r.2, rfl⟩, r.1, rfl⟩

theorem evens_refines : Refines evens evensSpec evensR where
  below := evens_below_spec
  above := evens_above_spec
  up := evens_up_spec
  down := evens_down_spec
  roomBelow := RoomRefines.of_room (fun _ _ => rfl) fun s a r =>
    ⟨_, rfl, by rw [is_none_spec, r.1]⟩
  roomAbove := RoomRefines.of_room (fun _ _ => rfl) fun s a r =>
    ⟨_, rfl, by rw [is_none_spec, r.2]⟩
  holdsUp s a r := ⟨_, rfl, by rw [is_some_spec, r.1]; rfl⟩
  holdsDown s a r := ⟨_, rfl, by rw [is_some_spec, r.2]; rfl⟩
  wake _ _ _ := rfl

/-! ## `Slot` -/

theorem slot_below_spec :
    StepRefines slot.below slotSpec.takeBelow slotSpec.roomBelow slotSpec.wake
      slotSpec.Inv slotR := by
  intro I B src O Rs hs now s a i b r _ hi
  cases e : s.up with
  | some x =>
    refine ⟨none, s, i, [], a, b, ?_, Gives.nil _, hi, Or.inl ⟨rfl, by simp, rfl⟩, r,
      fun fit => ?_, fun _ => rfl⟩
    · simp [fictionet_core_examples.stack.Slot.Insts.Fictionet_coreSMUpU8.step, e]
    · have full : a.up = some x := r.1 ▸ e
      obtain ⟨_, room⟩ := hs.fits_room hi fit
      cases full.symm.trans room
  | none =>
    obtain ⟨o, i', b', eo, ed, g, hi'⟩ := hs.shows hi
    cases o with
    | none =>
      refine ⟨none, s, i, [], a, b, ?_, Gives.nil _, hi,
        Or.inl ⟨rfl, by simp, rfl⟩, r, fun fit => absurd fit.1 (O.none_same g).1,
        fun _ => rfl⟩
      simp [fictionet_core_examples.stack.Slot.Insts.Fictionet_coreSMUpU8.step, e, eo]
    | some x =>
      have ha : a.up = none := by rw [← r.1]; exact e
      refine ⟨some now, { s with up := some x }, i', [x], _, b', ?_,
        Gives.some g (Gives.nil _), hi', Or.inr ⟨x, rfl, by simp, ha, rfl⟩, ⟨rfl, r.2⟩,
        fun _ => by simp, fun ne => absurd rfl ne⟩
      simp [fictionet_core_examples.stack.Slot.Insts.Fictionet_coreSMUpU8.step, e, eo, ed]

theorem slot_above_spec :
    StepRefines slot.above slotSpec.takeAbove slotSpec.roomAbove slotSpec.wake
      slotSpec.Inv slotR := by
  intro I B src O Rs hs now s a i b r _ hi
  cases e : s.down with
  | some x =>
    refine ⟨none, s, i, [], a, b, ?_, Gives.nil _, hi, Or.inl ⟨rfl, by simp, rfl⟩, r,
      fun fit => ?_, fun _ => rfl⟩
    · simp [fictionet_core_examples.stack.Slot.Insts.Fictionet_coreSMDownU8.step, e]
    · have full : a.down = some x := r.2 ▸ e
      obtain ⟨_, room⟩ := hs.fits_room hi fit
      cases full.symm.trans room
  | none =>
    obtain ⟨o, i', b', eo, ed, g, hi'⟩ := hs.shows hi
    cases o with
    | none =>
      refine ⟨none, s, i, [], a, b, ?_, Gives.nil _, hi,
        Or.inl ⟨rfl, by simp, rfl⟩, r, fun fit => absurd fit.1 (O.none_same g).1,
        fun _ => rfl⟩
      simp [fictionet_core_examples.stack.Slot.Insts.Fictionet_coreSMDownU8.step, e, eo]
    | some x =>
      have ha : a.down = none := by rw [← r.2]; exact e
      refine ⟨some now, { s with down := some x }, i', [x], _, b', ?_,
        Gives.some g (Gives.nil _), hi', Or.inr ⟨x, rfl, by simp, ha, rfl⟩, ⟨r.1, rfl⟩,
        fun _ => by simp, fun ne => absurd rfl ne⟩
      simp [fictionet_core_examples.stack.Slot.Insts.Fictionet_coreSMDownU8.step, e, eo, ed]

/-- A pull gives the byte in the place and empties it. -/
theorem slot_up_next (s : fictionet_core_examples.stack.Slot) :
    slot.up.next s = ok (s.up, { s with up := none }) := rfl

/-- `front` shows the byte `next` gives, and `discard` empties the place as
`next` does. -/
theorem slot_up_in_place : InPlace slot.up := by
  intro s
  refine ⟨s.up, { s with up := none }, ?_, rfl, rfl⟩
  show fictionet_core_examples.stack.Slot.Insts.Fictionet_coreSourceUpU8.front s = ok s.up
  unfold fictionet_core_examples.stack.Slot.Insts.Fictionet_coreSourceUpU8.front
  cases s.up <;> rfl

theorem slot_up_spec : SourceRefines slot.up slotSpec.up slotR := by
  refine ⟨?_, ready_default rfl rfl, slot_up_in_place.front _⟩
  intro s a r
  exact ⟨s.up, { s with up := none }, _, rfl, ⟨r.1, rfl⟩, rfl, r.2⟩

/-- A pull gives the byte in the place and empties it. -/
theorem slot_down_next (s : fictionet_core_examples.stack.Slot) :
    slot.down.next s = ok (s.down, { s with down := none }) := rfl

/-- `front` shows the byte `next` gives, and `discard` empties the place as
`next` does. -/
theorem slot_down_in_place : InPlace slot.down := by
  intro s
  refine ⟨s.down, { s with down := none }, ?_, rfl, rfl⟩
  show fictionet_core_examples.stack.Slot.Insts.Fictionet_coreSourceDownU8.front s = ok s.down
  unfold fictionet_core_examples.stack.Slot.Insts.Fictionet_coreSourceDownU8.front
  cases s.down <;> rfl

theorem slot_down_spec : SourceRefines slot.down slotSpec.down slotR := by
  refine ⟨?_, ready_default rfl rfl, slot_down_in_place.front _⟩
  intro s a r
  exact ⟨s.down, { s with down := none }, _, rfl, ⟨r.2, rfl⟩, r.1, rfl⟩

theorem slot_refines : Refines slot slotSpec slotR where
  below := slot_below_spec
  above := slot_above_spec
  up := slot_up_spec
  down := slot_down_spec
  roomBelow := RoomRefines.of_room (fun _ _ => rfl) fun s a r =>
    ⟨_, rfl, by rw [is_none_spec, r.1]⟩
  roomAbove := RoomRefines.of_room (fun _ _ => rfl) fun s a r =>
    ⟨_, rfl, by rw [is_none_spec, r.2]⟩
  holdsUp s a r := ⟨_, rfl, by rw [is_some_spec, r.1]; rfl⟩
  holdsDown s a r := ⟨_, rfl, by rw [is_some_spec, r.2]; rfl⟩
  wake _ _ _ := rfl

/-! ## `Clear` -/

/-- The translated `Clear` as a two-way machine. -/
abbrev clearing : Layer fictionet_core_examples.stack.Clear U8 U8 U8 U8 where
  below := fictionet_core_examples.stack.Clear.Insts.Fictionet_coreSMUpU8
  above := fictionet_core_examples.stack.Clear.Insts.Fictionet_coreSMDownU8
  up := fictionet_core_examples.stack.Clear.Insts.Fictionet_coreSourceUpU8
  down := fictionet_core_examples.stack.Clear.Insts.Fictionet_coreSourceDownU8
  roomBelow := fictionet_core_examples.stack.Clear.Insts.Fictionet_coreRoomUpU8
  roomAbove := fictionet_core_examples.stack.Clear.Insts.Fictionet_coreRoomDownU8
  holdsUp := fictionet_core_examples.stack.Clear.Insts.Fictionet_coreHoldsUpU8
  holdsDown := fictionet_core_examples.stack.Clear.Insts.Fictionet_coreHoldsDownU8
  wake := fictionet_core_examples.stack.Clear.Insts.Fictionet_coreWake

/-- A `Clear` against its spec state: the same two places. -/
def clearR (s : fictionet_core_examples.stack.Clear) (a : Held) : Prop := s.up = a.up ∧ s.down = a.down

theorem clear_below_spec :
    StepRefines clearing.below clearSpec.takeBelow clearSpec.roomBelow clearSpec.wake
      clearSpec.Inv clearR := by
  intro I B src O Rs hs now s a i b r _ hi
  cases e : s.up with
  | some x =>
    refine ⟨none, s, i, [], a, b, ?_, Gives.nil _, hi, Or.inl ⟨rfl, by simp, rfl⟩, r,
      fun fit => ?_, fun _ => rfl⟩
    · simp [fictionet_core_examples.stack.Clear.Insts.Fictionet_coreSMUpU8.step, e]
    · have full : a.up = some x := r.1 ▸ e
      obtain ⟨_, room⟩ := hs.fits_room hi fit
      cases full.symm.trans room
  | none =>
    obtain ⟨o, i', b', eo, ed, g, hi'⟩ := hs.shows hi
    cases o with
    | none =>
      refine ⟨none, s, i, [], a, b, ?_, Gives.nil _, hi,
        Or.inl ⟨rfl, by simp, rfl⟩, r, fun fit => absurd fit.1 (O.none_same g).1,
        fun _ => rfl⟩
      simp [fictionet_core_examples.stack.Clear.Insts.Fictionet_coreSMUpU8.step, e, eo]
    | some x =>
      have ha : a.up = none := by rw [← r.1]; exact e
      refine ⟨some now, { s with up := some (clear x) }, i', [x], _, b', ?_,
        Gives.some g (Gives.nil _), hi', Or.inr ⟨x, rfl, by simp, ha, rfl⟩, ⟨rfl, r.2⟩,
        fun _ => by simp, fun ne => absurd rfl ne⟩
      simp [fictionet_core_examples.stack.Clear.Insts.Fictionet_coreSMUpU8.step, e, eo, ed, lift, clear]

theorem clear_above_spec :
    StepRefines clearing.above clearSpec.takeAbove clearSpec.roomAbove clearSpec.wake
      clearSpec.Inv clearR := by
  intro I B src O Rs hs now s a i b r _ hi
  cases e : s.down with
  | some x =>
    refine ⟨none, s, i, [], a, b, ?_, Gives.nil _, hi, Or.inl ⟨rfl, by simp, rfl⟩, r,
      fun fit => ?_, fun _ => rfl⟩
    · simp [fictionet_core_examples.stack.Clear.Insts.Fictionet_coreSMDownU8.step, e]
    · have full : a.down = some x := r.2 ▸ e
      obtain ⟨_, room⟩ := hs.fits_room hi fit
      cases full.symm.trans room
  | none =>
    obtain ⟨o, i', b', eo, ed, g, hi'⟩ := hs.shows hi
    cases o with
    | none =>
      refine ⟨none, s, i, [], a, b, ?_, Gives.nil _, hi,
        Or.inl ⟨rfl, by simp, rfl⟩, r, fun fit => absurd fit.1 (O.none_same g).1,
        fun _ => rfl⟩
      simp [fictionet_core_examples.stack.Clear.Insts.Fictionet_coreSMDownU8.step, e, eo]
    | some x =>
      have ha : a.down = none := by rw [← r.2]; exact e
      refine ⟨some now, { s with down := some (clear x) }, i', [x], _, b', ?_,
        Gives.some g (Gives.nil _), hi', Or.inr ⟨x, rfl, by simp, ha, rfl⟩, ⟨r.1, rfl⟩,
        fun _ => by simp, fun ne => absurd rfl ne⟩
      simp [fictionet_core_examples.stack.Clear.Insts.Fictionet_coreSMDownU8.step, e, eo, ed, lift, clear]

/-- `front` shows the byte `next` gives, and `discard` empties the place as
`next` does. -/
theorem clear_up_in_place : InPlace clearing.up := by
  intro s
  refine ⟨s.up, { s with up := none }, ?_, rfl, rfl⟩
  show fictionet_core_examples.stack.Clear.Insts.Fictionet_coreSourceUpU8.front s = ok s.up
  unfold fictionet_core_examples.stack.Clear.Insts.Fictionet_coreSourceUpU8.front
  cases s.up <;> rfl

theorem clear_up_spec : SourceRefines clearing.up clearSpec.up clearR := by
  refine ⟨?_, ready_default rfl rfl, clear_up_in_place.front _⟩
  intro s a r
  exact ⟨s.up, { s with up := none }, _, rfl, ⟨r.1, rfl⟩, rfl, r.2⟩

/-- `front` shows the byte `next` gives, and `discard` empties the place as
`next` does. -/
theorem clear_down_in_place : InPlace clearing.down := by
  intro s
  refine ⟨s.down, { s with down := none }, ?_, rfl, rfl⟩
  show fictionet_core_examples.stack.Clear.Insts.Fictionet_coreSourceDownU8.front s = ok s.down
  unfold fictionet_core_examples.stack.Clear.Insts.Fictionet_coreSourceDownU8.front
  cases s.down <;> rfl

theorem clear_down_spec : SourceRefines clearing.down clearSpec.down clearR := by
  refine ⟨?_, ready_default rfl rfl, clear_down_in_place.front _⟩
  intro s a r
  exact ⟨s.down, { s with down := none }, _, rfl, ⟨r.2, rfl⟩, r.1, rfl⟩

theorem clear_refines : Refines clearing clearSpec clearR where
  below := clear_below_spec
  above := clear_above_spec
  up := clear_up_spec
  down := clear_down_spec
  roomBelow := RoomRefines.of_room (fun _ _ => rfl) fun s a r =>
    ⟨_, rfl, by rw [is_none_spec, r.1]⟩
  roomAbove := RoomRefines.of_room (fun _ _ => rfl) fun s a r =>
    ⟨_, rfl, by rw [is_none_spec, r.2]⟩
  holdsUp s a r := ⟨_, rfl, by rw [is_some_spec, r.1]; rfl⟩
  holdsDown s a r := ⟨_, rfl, by rw [is_some_spec, r.2]; rfl⟩
  wake _ _ _ := rfl

/-! ## The two adapters -/

abbrev sameAdapter :=
  stack.Convert.Insts.Fictionet_coreStackAdapter (core.convert.FromSame U8)
    (core.convert.FromSame U8) (stack.Part.Blanket (stack.Up U8))
    (stack.Part.Blanket (stack.Down U8))


abbrev innerAdapter := fictionet_core_examples.stack.Inner.Insts.Fictionet_coreStackAdapterTaggedU8U8U8

/-- `Convert` between equal types changes nothing, moved out or read in
place. -/
theorem same_refines : AdapterRefines sameAdapter id id :=
  convert_refines (convert_same U8) (convert_same U8) (part_same _) (part_same _)

/-- `Inner` gives the byte inside the item going up: moved out or read in
place, it is the same byte. -/
theorem inner_refines : AdapterRefines innerAdapter (fun item => item.byte_up) id :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-! ## Two layers, then three -/

abbrev Two := stack.Stack fictionet_core_examples.stack.Evens fictionet_core_examples.stack.Slot (stack.Convert U8 U8 U8 U8)
abbrev Three := stack.Stack Two fictionet_core_examples.stack.Clear (stack.Convert U8 U8 U8 U8)

/-- `Evens` under a `Slot`, joined by `Convert`. -/
abbrev two : Layer Two U8 U8 U8 U8 := evens.stack slot sameAdapter

/-- `two` under a `Clear`, joined by `Convert`. -/
abbrev three : Layer Three U8 U8 U8 U8 := two.stack clearing sameAdapter

/-- `Evens` under a `Slot` refines the pair's spec. -/
theorem two_refines : Refines two twoSpec (stackR evensR slotR) :=
  stack_refines evens_refines slot_refines same_refines evens_laws slot_laws evens_progress
    slot_progress _ (Spec.Even.of_rooms (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl))

/-- The stack of three refines its spec: `stack_refines` again, with the
pair as the lower machine. -/
theorem three_refines : Refines three threeSpec (stackR (stackR evensR slotR) clearR) :=
  stack_refines two_refines clear_refines same_refines two_laws clear_laws two_progress
    clear_progress _ (Spec.Even.of_rooms (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl))

/-! ## The translated uses of the stack -/

theorem below_spec {S : Type} (src : Source S (stack.Up U8)) (s : Three) (now : Time) (i : S) :
    fictionet_core_examples.stack.below src s now i = three.below.step src s now i := rfl

theorem above_spec {S : Type} (src : Source S (stack.Down U8)) (s : Three) (now : Time)
    (i : S) : fictionet_core_examples.stack.above src s now i = three.above.step src s now i := rfl

theorem up_spec (s : Three) : fictionet_core_examples.stack.up s = three.up.next s := rfl

theorem down_spec (s : Three) : fictionet_core_examples.stack.down s = three.down.next s := rfl

theorem up_front_spec (s : Three) : fictionet_core_examples.stack.up_front s = three.up.front s := rfl

theorem up_discard_spec (s : Three) : fictionet_core_examples.stack.up_discard s = three.up.discard s := rfl

theorem down_front_spec (s : Three) : fictionet_core_examples.stack.down_front s = three.down.front s := rfl

theorem down_discard_spec (s : Three) :
    fictionet_core_examples.stack.down_discard s = three.down.discard s := rfl

/-! ## The stack read in place

`front` then `discard` is `next`, for the stack's two outputs and for the
four sources inside it that a neighbor reads across a join. -/

/-- Going up, the stack of three shows the byte its top layer holds. -/
theorem three_up_in_place : InPlace three.up := clear_up_in_place.stack_up

/-- Going down, it shows the byte its bottom layer holds, two stacks in. -/
theorem three_down_in_place : InPlace three.down :=
  evens_down_in_place.stack_down.stack_down

/-- What the top `Clear` reads from the pair below it, through `Convert`. -/
theorem three_join_up_in_place :
    InPlace (stack.Side.Insts.Fictionet_coreSourceUp sameAdapter two.up) :=
  (slot_up_in_place.stack_up).side_up same_refines.up same_refines.up_ref

/-- What the pair reads from the top `Clear`, through `Convert`. -/
theorem three_join_down_in_place :
    InPlace (stack.Side.Insts.Fictionet_coreSourceDown sameAdapter clearing.down) :=
  clear_down_in_place.side_down same_refines.down same_refines.down_ref

/-- What the middle `Slot` reads from `Evens`, through `Convert`. -/
theorem two_join_up_in_place :
    InPlace (stack.Side.Insts.Fictionet_coreSourceUp sameAdapter evens.up) :=
  evens_up_in_place.side_up same_refines.up same_refines.up_ref

/-- What `Evens` reads from the middle `Slot`, through `Convert`. -/
theorem two_join_down_in_place :
    InPlace (stack.Side.Insts.Fictionet_coreSourceDown sameAdapter slot.down) :=
  slot_down_in_place.side_down same_refines.down same_refines.down_ref

/-- On the translated functions: reading the stack's upward byte in place
and dropping it gives the byte and leaves the stack that `up` does. -/
theorem three_up_front_discard (s : Three) :
    ∃ o s', fictionet_core_examples.stack.up_front s = ok o ∧ fictionet_core_examples.stack.up_discard s = ok s' ∧
      fictionet_core_examples.stack.up s = ok (o, s') :=
  three_up_in_place s

/-- The same for the stack's downward byte. -/
theorem three_down_front_discard (s : Three) :
    ∃ o s', fictionet_core_examples.stack.down_front s = ok o ∧ fictionet_core_examples.stack.down_discard s = ok s' ∧
      fictionet_core_examples.stack.down s = ok (o, s') :=
  three_down_in_place s

/-- The spec state every layer starts in. -/
def empty : Held := ⟨⟨[], [], [], []⟩, none, none⟩

theorem evens_new_spec : fictionet_core_examples.stack.Evens.new = ok ⟨none, none⟩ := rfl

theorem slot_new_spec : fictionet_core_examples.stack.Slot.new = ok ⟨none, none⟩ := rfl

theorem clear_new_spec : fictionet_core_examples.stack.Clear.new = ok ⟨none, none⟩ := rfl

/-- `three` builds the stack with every place empty. -/
theorem three_spec : ∃ s, fictionet_core_examples.stack.three = ok s ∧
    stackR (stackR evensR slotR) clearR s ((empty, empty), empty) := by
  simp [fictionet_core_examples.stack.three, evens_new_spec, slot_new_spec, clear_new_spec,
    stack.StackLUConvert.new, stack.Stack.with_adapter, stackR, evensR, slotR, clearR, empty]

/-- The translated constructor inhabits the same relation used by the
three-layer refinement proof. Wrapping its infallible result in `some`
only converts the constructor's return type. -/
theorem three_starts :
    Starts (fun _ : Unit => do
      let s ← fictionet_core_examples.stack.three
      ok (some s)) (fun _ => threeSpec)
      (stackR (stackR evensR slotR) clearR) (fun _ => True) := by
  intro _
  obtain ⟨s, e, related⟩ := three_spec
  exact ⟨some s, by simp [e], ((empty, empty), empty), ⟨⟨rfl, rfl⟩, rfl⟩, related⟩

/-- The two machines' constructors, as constructors that may refuse. Neither
does. -/
def evensNew (_ : Unit) : Result (Option fictionet_core_examples.stack.Evens) := do
  let s ← fictionet_core_examples.stack.Evens.new
  ok (some s)

def slotNew (_ : Unit) : Result (Option fictionet_core_examples.stack.Slot) := do
  let s ← fictionet_core_examples.stack.Slot.new
  ok (some s)

/-- Each translated machine starts in its spec. -/
theorem evens_starts : Starts evensNew (fun _ => evensSpec) evensR (fun _ => True) :=
  fun _ => ⟨some ⟨none, none⟩, by simp [evensNew, evens_new_spec], empty, rfl, rfl, rfl⟩

theorem slot_starts : Starts slotNew (fun _ => slotSpec) slotR (fun _ => True) :=
  fun _ => ⟨some ⟨none, none⟩, by simp [slotNew, slot_new_spec], empty, rfl, rfl, rfl⟩

/-- `stack_starts` on the two machines: stacked, they start in the pair's
spec, under the relation `stack_refines` uses. -/
theorem two_starts (adapter : stack.Convert U8 U8 U8 U8) :
    Starts (stackNew evensNew slotNew adapter) (fun _ => twoSpec) (stackR evensR slotR)
      (fun _ => True ∧ True) :=
  stack_starts evens_starts slot_starts adapter (fun _ => evensCalm.joint id id slotCalm)

/-- End to end, on the translated stack of three layers. Start from `three`
and let a world step it from below and from above, on any sources, and pull
its outputs, in any order and any number of times. Then each byte the middle
layer holds, going up or going down, is even, and so is the byte the top
layer holds going up. Going up, that is because `Evens` below gives only even
bytes; going down, and into the top layer, because the machine `Clear` clears
the lowest bit of every byte it takes. -/
theorem three_layers_hold_evens {s₀ s : Three} (h₀ : fictionet_core_examples.stack.three = ok s₀)
    (run : Reach three s₀ s) :
    (∀ x, s.lower.machine.upper.machine.up = some x → even x) ∧
    (∀ x, s.lower.machine.upper.machine.down = some x → even x) ∧
    (∀ x, s.upper.machine.up = some x → even x) := by
  obtain ⟨s₁, e, r⟩ := three_spec
  rw [h₀] at e
  simp only [ok.injEq] at e
  subst e
  have init : threeSpec.init ((empty, empty), empty) := ⟨⟨rfl, rfl⟩, rfl⟩
  obtain ⟨a, ⟨⟨-, mid⟩, top⟩, inv⟩ :=
    three_refines.reach three_laws r (three_laws.inv_init init) run
  obtain ⟨midUp, midDown, topUp⟩ := three_holds_evens inv
  exact ⟨fun x hx => midUp x (mid.1 ▸ hx), fun x hx => midDown x (mid.2 ▸ hx),
    fun x hx => topUp x (top.1 ▸ hx)⟩

/-- On the translated stack of three layers: a step that answers anything
but `now` answers the spec's wake, and no work was left waiting at `now`. A
stack cannot say it did nothing while a byte can cross between its layers. -/
theorem three_idle_step_rests {S B : Type} (src : Source S (stack.Up U8)) (O : Outlet B U8)
    (Rs : S → B → Prop) (hs : SourceRefines src O Rs) (now : Time) (s s' : Three)
    (a : (Held × Held) × Held) (i i' : S) (b : B) (w : Option Time)
    (r : stackR (stackR evensR slotR) clearR s a) (inv : threeSpec.Inv a) (hi : Rs i b)
    (step : fictionet_core_examples.stack.below src s now i = ok (w, s', i')) (quiet : w ≠ some now) :
    ∃ a', stackR (stackR evensR slotR) clearR s' a' ∧ w = threeSpec.wake a' ∧
      ¬ Due (threeSpec.wake a') now := by
  obtain ⟨w', s'', i'', xs, a', b', e, -, -, tk, r', -, wake⟩ :=
    three_refines.below src O Rs hs now s a i b r inv hi
  rw [below_spec, e] at step
  simp only [ok.injEq, Prod.mk.injEq] at step
  obtain ⟨rfl, rfl, rfl⟩ := step
  have idle : threeSpec.takeBelow a now xs false a' := by simpa [quiet] using tk
  refine ⟨a', r', wake quiet, fun due => ?_⟩
  have same := (three_progress.quietBelow idle).2
  rw [← same.wake] at due
  cases three_progress.worksBelow inv due idle

/-! ## A source whose batch disagrees with its pulls

One slot, read as whether it is occupied. The outlet lets a pull of an
occupied slot give the byte one or the byte two, and empty it. The source
shows the byte one in its batch, gives the byte two on `next`, and empties
the slot on `skip 1`. Each pull it makes is one the outlet allows, and so is
each skip of its batch, so the contract that checked those two apart
accepted it. A taker that reads the batch sees one; a taker that pulls sees
two. The contract now requires the batch to be what the pulls give, so it
rejects this source. -/

/-- The outlet: an occupied slot gives one or two, then is empty. -/
def eitherOut : Outlet Bool U8 where
  K := Nat
  rank := natRank
  measure b := if b then 1 else 0
  give b o b' := (b = true ∧ (o = some 1#u8 ∨ o = some 2#u8) ∧ b' = false) ∨
    (b = false ∧ o = none ∧ b' = false)
  holds b := b = true
  some_lt := by
    rintro b _ x (⟨rfl, -, rfl⟩ | ⟨-, e, -⟩)
    · show (if false = true then 1 else 0) < (if true = true then 1 else 0)
      decide
    · cases e
  some_holds := by
    rintro b _ x (⟨h, -, -⟩ | ⟨-, e, -⟩)
    · exact h
    · cases e
  none_same := by
    rintro b _ (⟨-, (e | e), -⟩ | ⟨rfl, -, rfl⟩)
    · cases e
    · cases e
    · exact ⟨by simp, rfl⟩

/-- The source: it shows one and gives two. -/
def disagree : Source Bool U8 where
  next s := if s then ok (some 2#u8, false) else ok (none, false)
  ready s := if s then ok (Slice.from [1#u8] (by simp; scalar_tac))
    else ok (Slice.from [] (by simp))
  skip s n := ok (s && decide (n.val = 0))
  front _ := ok none
  discard s := ok s
  octets s := Source.octets.default U8 s

/-- Each pull it makes is one the outlet allows. -/
theorem disagree_pulls_allowed (s b : Bool) (r : s = b) :
    ∃ o s' b', disagree.next s = ok (o, s') ∧ eitherOut.give b o b' ∧ s' = b' := by
  subst r
  cases s with
  | false => exact ⟨none, false, false, rfl, Or.inr ⟨rfl, rfl, rfl⟩, rfl⟩
  | true => exact ⟨some 2#u8, false, false, rfl, Or.inl ⟨rfl, Or.inr rfl, rfl⟩, rfl⟩

/-- Each skip of its batch is pulls the outlet allows. -/
theorem disagree_skips_allowed (s b : Bool) (r : s = b) :
    ∃ sl, disagree.ready s = ok sl ∧ ∀ n : Usize, n.val ≤ sl.val.length → ∃ s' b',
      disagree.skip s n = ok s' ∧ Gives eitherOut.give b (sl.val.take n.val) b' ∧ s' = b' := by
  subst r
  cases s with
  | false =>
    refine ⟨_, rfl, fun n hn => ⟨false, false, by simp [disagree], ?_, rfl⟩⟩
    simp at hn
    simp [hn]
    exact Gives.nil _
  | true =>
    refine ⟨_, rfl, fun n hn => ?_⟩
    simp at hn
    by_cases z : n.val = 0
    · refine ⟨true, true, by simp [disagree, z], ?_, rfl⟩
      simp [z]
      exact Gives.nil _
    · have one : n.val = 1 := by omega
      refine ⟨false, false, by simp [disagree, z], ?_, rfl⟩
      simp [one]
      exact Gives.some (Or.inl ⟨rfl, Or.inl rfl, rfl⟩) (Gives.nil _)

/-- Its batch and its pulls disagree: `ready` shows one, `next` gives two. -/
theorem disagree_disagrees :
    (∃ sl, disagree.ready true = ok sl ∧ sl.val = [1#u8]) ∧
      disagree.next true = ok (some 2#u8, false) :=
  ⟨⟨_, rfl, by simp⟩, rfl⟩

/-- The source contract rejects it. -/
theorem disagree_fails : ¬ SourceRefines disagree eitherOut (fun s b => s = b) := by
  intro h
  obtain ⟨sl, e, k⟩ := h.ready true true rfl
  simp only [disagree, ↓reduceIte, ok.injEq] at e
  subst e
  obtain ⟨s', -, p⟩ := k 1#usize (by simp)
  have first : (Slice.from [1#u8] (by simp; scalar_tac)).val.take (1#usize).val = [1#u8] := by
    simp
  rw [first] at p
  cases p with
  | cons e _ =>
    simp only [disagree, ↓reduceIte, ok.injEq, Prod.mk.injEq, Option.some.injEq] at e
    exact absurd e.1 (by decide)

#print axioms disagree_pulls_allowed
#print axioms disagree_skips_allowed
#print axioms disagree_disagrees
#print axioms disagree_fails

#print axioms clear_refines
#print axioms three_refines
#print axioms three_starts
#print axioms two_starts
#print axioms three_layers_hold_evens
#print axioms three_idle_step_rests
#print axioms three_up_in_place
#print axioms three_down_in_place
#print axioms three_join_up_in_place
#print axioms three_join_down_in_place
#print axioms two_join_up_in_place
#print axioms two_join_down_in_place
#print axioms three_up_front_discard
#print axioms three_down_front_discard
#print axioms inner_refines

end Machines.Example
