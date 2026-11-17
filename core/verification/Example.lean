module
public import Stack
public import ExampleSpec
@[expose] public section

/-! `stack_refines` applied twice, to a stack of three layers of small
machines translated with the crate (`core/src/stack/example.rs`), with the
specs in `ExampleSpec.lean`. Main has no real engines yet, so these stand
in. The last theorem is about the translated stack alone: whatever a world
does to it, the bytes its middle layer holds are even. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines.Example

abbrev evensBelow := stack.example.Evens.Insts.Fictionet_coreSMUpU8
abbrev evensAbove := stack.example.Evens.Insts.Fictionet_coreSMDownU8
abbrev evensUp := stack.example.Evens.Insts.Fictionet_coreSourceUpU8
abbrev evensDown := stack.example.Evens.Insts.Fictionet_coreSourceDownU8
abbrev slotBelow := stack.example.Slot.Insts.Fictionet_coreSMUpU8
abbrev slotAbove := stack.example.Slot.Insts.Fictionet_coreSMDownU8
abbrev slotUp := stack.example.Slot.Insts.Fictionet_coreSourceUpU8
abbrev slotDown := stack.example.Slot.Insts.Fictionet_coreSourceDownU8

/-- An `Evens` against its spec state: the same two places. -/
def evensR (s : stack.example.Evens) (a : Held) : Prop := s.up = a.up ∧ s.down = a.down

/-- A `Slot` against its spec state: the same two places. -/
def slotR (s : stack.example.Slot) (a : Held) : Prop := s.up = a.up ∧ s.down = a.down

/-! ## `Evens` -/

theorem evens_below_spec : StepRefines evensBelow evensSpec.takeBelow evensR := by
  intro I B src O Rs hs now s a i b r hi
  cases e : s.up with
  | some x =>
    refine ⟨none, s, i, [], a, b, ?_, Gives.nil _, hi, Or.inl ⟨rfl, by simp, rfl⟩, r⟩
    simp [stack.example.Evens.Insts.Fictionet_coreSMUpU8.step, e]
  | none =>
    obtain ⟨o, i', b', eo, g, hi'⟩ := hs.next i b hi
    cases o with
    | none =>
      refine ⟨none, s, i', [], a, b', ?_, Gives.none g (Gives.nil _), hi',
        Or.inl ⟨rfl, by simp, rfl⟩, r⟩
      simp [stack.example.Evens.Insts.Fictionet_coreSMUpU8.step, e, eo]
    | some x =>
      have ha : a.up = none := by rw [← r.1]; exact e
      by_cases ev : even x
      · have bit : (x &&& 1#u8) = 0#u8 := ev
        refine ⟨some now, { s with up := some x }, i', [x], _, b', ?_,
          Gives.some g (Gives.nil _), hi', Or.inr ⟨x, rfl, by simp, ha, rfl⟩,
          by simp [ev], r.2⟩
        simp [stack.example.Evens.Insts.Fictionet_coreSMUpU8.step, e, eo, lift, bit]
      · have bit : ¬ (x &&& 1#u8) = 0#u8 := ev
        refine ⟨some now, s, i', [x], _, b', ?_,
          Gives.some g (Gives.nil _), hi', Or.inr ⟨x, rfl, by simp, ha, rfl⟩,
          by simp [ev, e], r.2⟩
        simp [stack.example.Evens.Insts.Fictionet_coreSMUpU8.step, e, eo, lift, bit]

theorem evens_above_spec : StepRefines evensAbove evensSpec.takeAbove evensR := by
  intro I B src O Rs hs now s a i b r hi
  cases e : s.down with
  | some x =>
    refine ⟨none, s, i, [], a, b, ?_, Gives.nil _, hi, Or.inl ⟨rfl, by simp, rfl⟩, r⟩
    simp [stack.example.Evens.Insts.Fictionet_coreSMDownU8.step, e]
  | none =>
    obtain ⟨o, i', b', eo, g, hi'⟩ := hs.next i b hi
    cases o with
    | none =>
      refine ⟨none, s, i', [], a, b', ?_, Gives.none g (Gives.nil _), hi',
        Or.inl ⟨rfl, by simp, rfl⟩, r⟩
      simp [stack.example.Evens.Insts.Fictionet_coreSMDownU8.step, e, eo]
    | some x =>
      have ha : a.down = none := by rw [← r.2]; exact e
      refine ⟨some now, { s with down := some x }, i', [x], _, b', ?_,
        Gives.some g (Gives.nil _), hi', Or.inr ⟨x, rfl, by simp, ha, rfl⟩, r.1, rfl⟩
      simp [stack.example.Evens.Insts.Fictionet_coreSMDownU8.step, e, eo]

theorem evens_up_spec : SourceRefines evensUp evensSpec.up evensR := by
  refine ⟨?_, ready_default rfl rfl⟩
  intro s a r
  cases e : s.up with
  | none =>
    exact ⟨none, s, _, by simp [stack.example.Evens.Insts.Fictionet_coreSourceUpU8.next, e],
      ⟨by rw [← r.1, e], rfl⟩, e, r.2⟩
  | some x =>
    exact ⟨some x, { s with up := none }, _,
      by simp [stack.example.Evens.Insts.Fictionet_coreSourceUpU8.next, e],
      ⟨by rw [← r.1, e], rfl⟩, rfl, r.2⟩

theorem evens_down_spec : SourceRefines evensDown evensSpec.down evensR := by
  refine ⟨?_, ready_default rfl rfl⟩
  intro s a r
  cases e : s.down with
  | none =>
    exact ⟨none, s, _, by simp [stack.example.Evens.Insts.Fictionet_coreSourceDownU8.next, e],
      ⟨by rw [← r.2, e], rfl⟩, r.1, e⟩
  | some x =>
    exact ⟨some x, { s with down := none }, _,
      by simp [stack.example.Evens.Insts.Fictionet_coreSourceDownU8.next, e],
      ⟨by rw [← r.2, e], rfl⟩, r.1, rfl⟩

theorem evens_refines : Refines evensBelow evensAbove evensUp evensDown evensSpec evensR :=
  ⟨evens_below_spec, evens_above_spec, evens_up_spec, evens_down_spec⟩

/-! ## `Slot` -/

theorem slot_below_spec : StepRefines slotBelow slotSpec.takeBelow slotR := by
  intro I B src O Rs hs now s a i b r hi
  cases e : s.up with
  | some x =>
    refine ⟨none, s, i, [], a, b, ?_, Gives.nil _, hi, Or.inl ⟨rfl, by simp, rfl⟩, r⟩
    simp [stack.example.Slot.Insts.Fictionet_coreSMUpU8.step, e]
  | none =>
    obtain ⟨o, i', b', eo, g, hi'⟩ := hs.next i b hi
    cases o with
    | none =>
      refine ⟨none, s, i', [], a, b', ?_, Gives.none g (Gives.nil _), hi',
        Or.inl ⟨rfl, by simp, rfl⟩, r⟩
      simp [stack.example.Slot.Insts.Fictionet_coreSMUpU8.step, e, eo]
    | some x =>
      have ha : a.up = none := by rw [← r.1]; exact e
      refine ⟨some now, { s with up := some x }, i', [x], _, b', ?_,
        Gives.some g (Gives.nil _), hi', Or.inr ⟨x, rfl, by simp, ha, rfl⟩, rfl, r.2⟩
      simp [stack.example.Slot.Insts.Fictionet_coreSMUpU8.step, e, eo]

theorem slot_above_spec : StepRefines slotAbove slotSpec.takeAbove slotR := by
  intro I B src O Rs hs now s a i b r hi
  cases e : s.down with
  | some x =>
    refine ⟨none, s, i, [], a, b, ?_, Gives.nil _, hi, Or.inl ⟨rfl, by simp, rfl⟩, r⟩
    simp [stack.example.Slot.Insts.Fictionet_coreSMDownU8.step, e]
  | none =>
    obtain ⟨o, i', b', eo, g, hi'⟩ := hs.next i b hi
    cases o with
    | none =>
      refine ⟨none, s, i', [], a, b', ?_, Gives.none g (Gives.nil _), hi',
        Or.inl ⟨rfl, by simp, rfl⟩, r⟩
      simp [stack.example.Slot.Insts.Fictionet_coreSMDownU8.step, e, eo]
    | some x =>
      have ha : a.down = none := by rw [← r.2]; exact e
      refine ⟨some now, { s with down := some x }, i', [x], _, b', ?_,
        Gives.some g (Gives.nil _), hi', Or.inr ⟨x, rfl, by simp, ha, rfl⟩, r.1, rfl⟩
      simp [stack.example.Slot.Insts.Fictionet_coreSMDownU8.step, e, eo]

theorem slot_up_spec : SourceRefines slotUp slotSpec.up slotR := by
  refine ⟨?_, ready_default rfl rfl⟩
  intro s a r
  cases e : s.up with
  | none =>
    exact ⟨none, s, _, by simp [stack.example.Slot.Insts.Fictionet_coreSourceUpU8.next, e],
      ⟨by rw [← r.1, e], rfl⟩, e, r.2⟩
  | some x =>
    exact ⟨some x, { s with up := none }, _,
      by simp [stack.example.Slot.Insts.Fictionet_coreSourceUpU8.next, e],
      ⟨by rw [← r.1, e], rfl⟩, rfl, r.2⟩

theorem slot_down_spec : SourceRefines slotDown slotSpec.down slotR := by
  refine ⟨?_, ready_default rfl rfl⟩
  intro s a r
  cases e : s.down with
  | none =>
    exact ⟨none, s, _, by simp [stack.example.Slot.Insts.Fictionet_coreSourceDownU8.next, e],
      ⟨by rw [← r.2, e], rfl⟩, r.1, e⟩
  | some x =>
    exact ⟨some x, { s with down := none }, _,
      by simp [stack.example.Slot.Insts.Fictionet_coreSourceDownU8.next, e],
      ⟨by rw [← r.2, e], rfl⟩, r.1, rfl⟩

theorem slot_refines : Refines slotBelow slotAbove slotUp slotDown slotSpec slotR :=
  ⟨slot_below_spec, slot_above_spec, slot_up_spec, slot_down_spec⟩

/-! ## The two adapters -/

abbrev sameAdapter :=
  stack.Convert.Insts.Fictionet_coreStackAdapter (core.convert.FromSame U8)
    (core.convert.FromSame U8)

abbrev clearAdapter := stack.example.Clear.Insts.Fictionet_coreStackAdapterU8U8U8U8

/-- `Convert` between equal types changes nothing. -/
theorem same_refines : AdapterRefines sameAdapter id id :=
  convert_refines (convert_same U8) (convert_same U8)

/-- `Clear` is `clear` both ways. -/
theorem clear_refines : AdapterRefines clearAdapter clear clear :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-! ## Two layers, then three -/

abbrev Two := stack.Stack stack.example.Evens stack.example.Slot (stack.Convert U8 U8 U8 U8)
abbrev Three := stack.Stack Two stack.example.Slot stack.example.Clear

abbrev twoBelow : SM Two (stack.Up U8) :=
  stack.Stack.Insts.Fictionet_coreSMUp sameAdapter evensBelow evensUp evensAbove slotBelow slotDown
abbrev twoAbove : SM Two (stack.Down U8) :=
  stack.Stack.Insts.Fictionet_coreSMDown sameAdapter slotAbove slotDown slotBelow evensAbove
    evensUp
abbrev twoUp : Source Two (stack.Up U8) :=
  stack.Stack.Insts.Fictionet_coreSourceUp stack.example.Evens (stack.Convert U8 U8 U8 U8) slotUp
abbrev twoDown : Source Two (stack.Down U8) :=
  stack.Stack.Insts.Fictionet_coreSourceDown stack.example.Slot (stack.Convert U8 U8 U8 U8)
    evensDown

abbrev threeBelow : SM Three (stack.Up U8) :=
  stack.Stack.Insts.Fictionet_coreSMUp clearAdapter twoBelow twoUp twoAbove slotBelow slotDown
abbrev threeAbove : SM Three (stack.Down U8) :=
  stack.Stack.Insts.Fictionet_coreSMDown clearAdapter slotAbove slotDown slotBelow twoAbove twoUp
abbrev threeUp : Source Three (stack.Up U8) :=
  stack.Stack.Insts.Fictionet_coreSourceUp Two stack.example.Clear slotUp
abbrev threeDown : Source Three (stack.Down U8) :=
  stack.Stack.Insts.Fictionet_coreSourceDown stack.example.Slot stack.example.Clear twoDown

/-- `Evens` under a `Slot` refines the pair's spec. -/
theorem two_refines :
    Refines twoBelow twoAbove twoUp twoDown twoSpec (stackR evensR slotR) :=
  stack_refines evens_refines slot_refines same_refines _

/-- The stack of three refines its spec: `stack_refines` again, with the
pair as the lower machine. -/
theorem three_refines :
    Refines threeBelow threeAbove threeUp threeDown threeSpec
      (stackR (stackR evensR slotR) slotR) :=
  stack_refines two_refines slot_refines clear_refines _

/-! ## The translated uses of the stack -/

theorem below_spec {S : Type} (src : Source S (stack.Up U8)) (s : Three) (now : Time) (i : S) :
    stack.example.below src s now i = threeBelow.step src s now i := rfl

theorem above_spec {S : Type} (src : Source S (stack.Down U8)) (s : Three) (now : Time)
    (i : S) : stack.example.above src s now i = threeAbove.step src s now i := rfl

theorem up_spec (s : Three) : stack.example.up s = threeUp.next s := rfl

theorem down_spec (s : Three) : stack.example.down s = threeDown.next s := rfl

/-- The spec state every layer starts in. -/
def empty : Held := ⟨⟨[], [], [], []⟩, none, none⟩

theorem evens_new_spec : stack.example.Evens.new = ok ⟨none, none⟩ := rfl

theorem slot_new_spec : stack.example.Slot.new = ok ⟨none, none⟩ := rfl

/-- `three` builds the stack with every place empty. -/
theorem three_spec : ∃ s, stack.example.three = ok s ∧
    stackR (stackR evensR slotR) slotR s ((empty, empty), empty) := by
  simp [stack.example.three, evens_new_spec, slot_new_spec, stack.StackLUConvert.new,
    stack.Stack.with_adapter, stackR, evensR, slotR, empty]

/-- The translated constructor inhabits the same relation used by the
three-layer refinement proof. Wrapping its infallible result in `some`
only converts the constructor's return type. -/
theorem three_starts :
    Starts (fun _ : Unit => do
      let s ← stack.example.three
      ok (some s)) (fun _ => threeSpec)
      (stackR (stackR evensR slotR) slotR) (fun _ => True) := by
  intro _
  obtain ⟨s, e, related⟩ := three_spec
  exact ⟨some s, by simp [e], ((empty, empty), empty), ⟨⟨rfl, rfl⟩, rfl⟩, related⟩

#print axioms three_starts

/-- End to end, on the translated stack of three layers. Start from `three`
and let a world step it from below and from above, on any sources, and pull
its outputs, in any order and any number of times. Then each byte the middle
layer holds, going up or going down, is even, and so is the byte the top
layer holds going up. Going up, that is because `Evens` below gives only even
bytes; going down, and into the top layer, because the adapter `Clear` clears
the lowest bit. -/
theorem three_layers_hold_evens {s₀ s : Three} (h₀ : stack.example.three = ok s₀)
    (run : Reach threeBelow threeAbove threeUp threeDown s₀ s) :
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

/-! An allowed output need not be the output a source actually supplies.
The outlet below allows a byte or an empty pull. The concrete source takes
the empty alternative. Even with room, a consumer cannot take the byte. -/

private def optionalByte : Outlet Bool U8 where
  K := Nat
  rank := natRank
  measure b := if b then 1 else 0
  give b o b' := (o = none ∧ b' = b) ∨
    (b = true ∧ o = some 0#u8 ∧ b' = false)
  some_lt := by
    rintro b b' x (⟨e, -⟩ | ⟨rfl, -, rfl⟩)
    · cases e
    · exact Nat.zero_lt_succ 0
  none_le := by
    rintro b b' (⟨-, rfl⟩ | ⟨-, e, -⟩)
    · exact Or.inr rfl
    · cases e

private def emptySource : Source Bool U8 where
  next b := ok (none, b)
  ready := Source.ready.default U8
  skip := Source.skip.default U8

private theorem emptySource_refines : SourceRefines emptySource optionalByte Eq := by
  refine ⟨?_, ready_default rfl rfl⟩
  rintro b _ rfl
  exact ⟨none, b, b, rfl, Or.inl ⟨rfl, rfl⟩, rfl⟩

/-- The translated holder has room and its neighbor's outlet allows a
byte, but the actual neighbor gives nothing. Every matching source run
takes no bytes. Requiring a pull merely because one is allowed rejects
this correct translated machine. -/
theorem slot_allowed_is_not_offered :
    ∃ (src : Source Bool U8) (O : Outlet Bool U8),
      SourceRefines src O Eq ∧
      (∃ x b, O.give true (some x) b) ∧
      slotBelow.step src ⟨none, none⟩ 0#u64 true =
        ok (none, ⟨none, none⟩, true) ∧
      ∀ xs, Gives O.give true xs true → xs = [] := by
  refine ⟨emptySource, optionalByte, emptySource_refines,
    ⟨0#u8, false, Or.inr ⟨rfl, rfl, rfl⟩⟩, ?_, ?_⟩
  · simp [stack.example.Slot.Insts.Fictionet_coreSMUpU8.step, emptySource]
  intro xs h
  by_contra ne
  exact (Nat.lt_irrefl _) ((optionalByte.gives_falls h).2 ne)

/-- Replacing an actual offer by an existential transition makes the
proposed progress conjunct inconsistent with the translated holder. -/
theorem slot_rejects_allowed_progress :
    ¬ (∀ {I B : Type} (src : Source I U8) (O : Outlet B U8) (Rs : I → B → Prop),
      SourceRefines src O Rs → ∀ (now : Time) s a i b, slotR s a → Rs i b →
      ∃ w s' i' xs a' b', slotBelow.step src s now i = ok (w, s', i') ∧
        Gives O.give b xs b' ∧ Rs i' b' ∧
        slotSpec.takeBelow a now xs (decide (w = some now)) a' ∧ slotR s' a' ∧
        (a.up = none → (∃ x b₁, O.give b (some x) b₁) → xs ≠ [])) := by
  intro progress
  obtain ⟨w, s', i', xs, a', b', e, g, rs, -, -, takes⟩ :=
    progress emptySource optionalByte Eq emptySource_refines 0#u64
      ⟨none, none⟩ empty true true ⟨rfl, rfl⟩ rfl
  have actual : slotBelow.step emptySource ⟨none, none⟩ 0#u64 true =
      ok (none, ⟨none, none⟩, true) := by
    simp [stack.example.Slot.Insts.Fictionet_coreSMUpU8.step, emptySource]
  rw [actual] at e
  simp only [ok.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  subst b'
  exact Nat.lt_irrefl _ ((optionalByte.gives_falls g).2
    (takes rfl ⟨0#u8, false, Or.inr ⟨rfl, rfl, rfl⟩⟩))

/-- With room and an item actually supplied by `next`, the translated
holder takes it. This uses the same witness as its existing refinement
proof and covers every source and every byte. -/
theorem slot_takes_offered {I B : Type} (src : Source I U8) (O : Outlet B U8)
    (Rs : I → B → Prop) (hs : SourceRefines src O Rs)
    (now : Time) (s : stack.example.Slot) (a : Held) (i : I) (b : B)
    (r : slotR s a) (hi : Rs i b) (room : a.up = none)
    (offered : ∃ x i', src.next i = ok (some x, i')) :
    ∃ w s' i' xs a' b', slotBelow.step src s now i = ok (w, s', i') ∧
      Gives O.give b xs b' ∧ Rs i' b' ∧
      slotSpec.takeBelow a now xs (decide (w = some now)) a' ∧
      slotR s' a' ∧ xs ≠ [] := by
  obtain ⟨x, j, offered⟩ := offered
  obtain ⟨o, i', b', eo, g, hi'⟩ := hs.next i b hi
  rw [offered] at eo
  simp only [ok.injEq, Prod.mk.injEq] at eo
  obtain ⟨rfl, rfl⟩ := eo
  have emptyUp : s.up = none := r.1.trans room
  refine ⟨some now, { s with up := some x }, j, [x], _, b', ?_,
    Gives.some g (Gives.nil _), hi',
    Or.inr ⟨x, rfl, by simp, room, rfl⟩, ⟨rfl, r.2⟩, by simp⟩
  simp [stack.example.Slot.Insts.Fictionet_coreSMUpU8.step, emptyUp, offered]

#print axioms slot_allowed_is_not_offered
#print axioms slot_rejects_allowed_progress
#print axioms slot_takes_offered

end Machines.Example
