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

/-- The translated `Evens` as a two-way machine. -/
abbrev evens : Layer stack.example.Evens U8 U8 U8 U8 where
  below := stack.example.Evens.Insts.Fictionet_coreSMUpU8
  above := stack.example.Evens.Insts.Fictionet_coreSMDownU8
  up := stack.example.Evens.Insts.Fictionet_coreSourceUpU8
  down := stack.example.Evens.Insts.Fictionet_coreSourceDownU8
  roomBelow := stack.example.Evens.Insts.Fictionet_coreRoomUpU8
  roomAbove := stack.example.Evens.Insts.Fictionet_coreRoomDownU8
  holdsUp := stack.example.Evens.Insts.Fictionet_coreHoldsUpU8
  holdsDown := stack.example.Evens.Insts.Fictionet_coreHoldsDownU8
  wake := stack.example.Evens.Insts.Fictionet_coreWake

/-- The translated `Slot` as a two-way machine. -/
abbrev slot : Layer stack.example.Slot U8 U8 U8 U8 where
  below := stack.example.Slot.Insts.Fictionet_coreSMUpU8
  above := stack.example.Slot.Insts.Fictionet_coreSMDownU8
  up := stack.example.Slot.Insts.Fictionet_coreSourceUpU8
  down := stack.example.Slot.Insts.Fictionet_coreSourceDownU8
  roomBelow := stack.example.Slot.Insts.Fictionet_coreRoomUpU8
  roomAbove := stack.example.Slot.Insts.Fictionet_coreRoomDownU8
  holdsUp := stack.example.Slot.Insts.Fictionet_coreHoldsUpU8
  holdsDown := stack.example.Slot.Insts.Fictionet_coreHoldsDownU8
  wake := stack.example.Slot.Insts.Fictionet_coreWake

/-- An `Evens` against its spec state: the same two places. -/
def evensR (s : stack.example.Evens) (a : Held) : Prop := s.up = a.up ∧ s.down = a.down

/-- A `Slot` against its spec state: the same two places. -/
def slotR (s : stack.example.Slot) (a : Held) : Prop := s.up = a.up ∧ s.down = a.down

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
      fun room => ?_, fun _ => rfl⟩
    · simp [stack.example.Evens.Insts.Fictionet_coreSMUpU8.step, e]
    · have full : a.up = some x := r.1 ▸ e
      cases full.symm.trans room
  | none =>
    obtain ⟨o, i', b', eo, g, hi'⟩ := hs.next i b hi
    cases o with
    | none =>
      refine ⟨none, s, i', [], a, b', ?_, Gives.none g (Gives.nil _), hi',
        Or.inl ⟨rfl, by simp, rfl⟩, r, fun _ holds => absurd holds (O.none_same g).1,
        fun _ => rfl⟩
      simp [stack.example.Evens.Insts.Fictionet_coreSMUpU8.step, e, eo]
    | some x =>
      have ha : a.up = none := by rw [← r.1]; exact e
      by_cases ev : even x
      · have bit : (x &&& 1#u8) = 0#u8 := ev
        refine ⟨some now, { s with up := some x }, i', [x], _, b', ?_,
          Gives.some g (Gives.nil _), hi', Or.inr ⟨x, rfl, by simp, ha, rfl⟩,
          ⟨by simp [ev], r.2⟩, fun _ _ => by simp, fun ne => absurd rfl ne⟩
        simp [stack.example.Evens.Insts.Fictionet_coreSMUpU8.step, e, eo, lift, bit]
      · have bit : ¬ (x &&& 1#u8) = 0#u8 := ev
        refine ⟨some now, s, i', [x], _, b', ?_,
          Gives.some g (Gives.nil _), hi', Or.inr ⟨x, rfl, by simp, ha, rfl⟩,
          ⟨by simp [ev, e], r.2⟩, fun _ _ => by simp, fun ne => absurd rfl ne⟩
        simp [stack.example.Evens.Insts.Fictionet_coreSMUpU8.step, e, eo, lift, bit]

theorem evens_above_spec :
    StepRefines evens.above evensSpec.takeAbove evensSpec.roomAbove evensSpec.wake
      evensSpec.Inv evensR := by
  intro I B src O Rs hs now s a i b r _ hi
  cases e : s.down with
  | some x =>
    refine ⟨none, s, i, [], a, b, ?_, Gives.nil _, hi, Or.inl ⟨rfl, by simp, rfl⟩, r,
      fun room => ?_, fun _ => rfl⟩
    · simp [stack.example.Evens.Insts.Fictionet_coreSMDownU8.step, e]
    · have full : a.down = some x := r.2 ▸ e
      cases full.symm.trans room
  | none =>
    obtain ⟨o, i', b', eo, g, hi'⟩ := hs.next i b hi
    cases o with
    | none =>
      refine ⟨none, s, i', [], a, b', ?_, Gives.none g (Gives.nil _), hi',
        Or.inl ⟨rfl, by simp, rfl⟩, r, fun _ holds => absurd holds (O.none_same g).1,
        fun _ => rfl⟩
      simp [stack.example.Evens.Insts.Fictionet_coreSMDownU8.step, e, eo]
    | some x =>
      have ha : a.down = none := by rw [← r.2]; exact e
      refine ⟨some now, { s with down := some x }, i', [x], _, b', ?_,
        Gives.some g (Gives.nil _), hi', Or.inr ⟨x, rfl, by simp, ha, rfl⟩, ⟨r.1, rfl⟩,
        fun _ _ => by simp, fun ne => absurd rfl ne⟩
      simp [stack.example.Evens.Insts.Fictionet_coreSMDownU8.step, e, eo]

theorem evens_up_spec : SourceRefines evens.up evensSpec.up evensR := by
  refine ⟨?_, ready_default rfl rfl⟩
  intro s a r
  cases e : s.up with
  | none =>
    exact ⟨none, s, _, by simp [stack.example.Evens.Insts.Fictionet_coreSourceUpU8.next, e]; rw [← e],
      ⟨by rw [← r.1, e], rfl⟩, e, r.2⟩
  | some x =>
    exact ⟨some x, { s with up := none }, _,
      by simp [stack.example.Evens.Insts.Fictionet_coreSourceUpU8.next, e, P.Insts.CoreOpsFunctionFnOnceTupleTUp.call_once,
        stack.Up.constructor],
      ⟨by rw [← r.1, e], rfl⟩, rfl, r.2⟩

theorem evens_down_spec : SourceRefines evens.down evensSpec.down evensR := by
  refine ⟨?_, ready_default rfl rfl⟩
  intro s a r
  cases e : s.down with
  | none =>
    exact ⟨none, s, _, by simp [stack.example.Evens.Insts.Fictionet_coreSourceDownU8.next, e]; rw [← e],
      ⟨by rw [← r.2, e], rfl⟩, r.1, e⟩
  | some x =>
    exact ⟨some x, { s with down := none }, _,
      by simp [stack.example.Evens.Insts.Fictionet_coreSourceDownU8.next, e, P.Insts.CoreOpsFunctionFnOnceTupleTDown.call_once,
        stack.Down.constructor],
      ⟨by rw [← r.2, e], rfl⟩, r.1, rfl⟩

theorem evens_refines : Refines evens evensSpec evensR where
  below := evens_below_spec
  above := evens_above_spec
  up := evens_up_spec
  down := evens_down_spec
  roomBelow s a r := ⟨_, rfl, by rw [is_none_spec, r.1]; rfl⟩
  roomAbove s a r := ⟨_, rfl, by rw [is_none_spec, r.2]; rfl⟩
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
      fun room => ?_, fun _ => rfl⟩
    · simp [stack.example.Slot.Insts.Fictionet_coreSMUpU8.step, e]
    · have full : a.up = some x := r.1 ▸ e
      cases full.symm.trans room
  | none =>
    obtain ⟨o, i', b', eo, g, hi'⟩ := hs.next i b hi
    cases o with
    | none =>
      refine ⟨none, s, i', [], a, b', ?_, Gives.none g (Gives.nil _), hi',
        Or.inl ⟨rfl, by simp, rfl⟩, r, fun _ holds => absurd holds (O.none_same g).1,
        fun _ => rfl⟩
      simp [stack.example.Slot.Insts.Fictionet_coreSMUpU8.step, e, eo]
    | some x =>
      have ha : a.up = none := by rw [← r.1]; exact e
      refine ⟨some now, { s with up := some x }, i', [x], _, b', ?_,
        Gives.some g (Gives.nil _), hi', Or.inr ⟨x, rfl, by simp, ha, rfl⟩, ⟨rfl, r.2⟩,
        fun _ _ => by simp, fun ne => absurd rfl ne⟩
      simp [stack.example.Slot.Insts.Fictionet_coreSMUpU8.step, e, eo]

theorem slot_above_spec :
    StepRefines slot.above slotSpec.takeAbove slotSpec.roomAbove slotSpec.wake
      slotSpec.Inv slotR := by
  intro I B src O Rs hs now s a i b r _ hi
  cases e : s.down with
  | some x =>
    refine ⟨none, s, i, [], a, b, ?_, Gives.nil _, hi, Or.inl ⟨rfl, by simp, rfl⟩, r,
      fun room => ?_, fun _ => rfl⟩
    · simp [stack.example.Slot.Insts.Fictionet_coreSMDownU8.step, e]
    · have full : a.down = some x := r.2 ▸ e
      cases full.symm.trans room
  | none =>
    obtain ⟨o, i', b', eo, g, hi'⟩ := hs.next i b hi
    cases o with
    | none =>
      refine ⟨none, s, i', [], a, b', ?_, Gives.none g (Gives.nil _), hi',
        Or.inl ⟨rfl, by simp, rfl⟩, r, fun _ holds => absurd holds (O.none_same g).1,
        fun _ => rfl⟩
      simp [stack.example.Slot.Insts.Fictionet_coreSMDownU8.step, e, eo]
    | some x =>
      have ha : a.down = none := by rw [← r.2]; exact e
      refine ⟨some now, { s with down := some x }, i', [x], _, b', ?_,
        Gives.some g (Gives.nil _), hi', Or.inr ⟨x, rfl, by simp, ha, rfl⟩, ⟨r.1, rfl⟩,
        fun _ _ => by simp, fun ne => absurd rfl ne⟩
      simp [stack.example.Slot.Insts.Fictionet_coreSMDownU8.step, e, eo]

theorem slot_up_spec : SourceRefines slot.up slotSpec.up slotR := by
  refine ⟨?_, ready_default rfl rfl⟩
  intro s a r
  cases e : s.up with
  | none =>
    exact ⟨none, s, _, by simp [stack.example.Slot.Insts.Fictionet_coreSourceUpU8.next, e]; rw [← e],
      ⟨by rw [← r.1, e], rfl⟩, e, r.2⟩
  | some x =>
    exact ⟨some x, { s with up := none }, _,
      by simp [stack.example.Slot.Insts.Fictionet_coreSourceUpU8.next, e, P.Insts.CoreOpsFunctionFnOnceTupleTUp.call_once,
        stack.Up.constructor],
      ⟨by rw [← r.1, e], rfl⟩, rfl, r.2⟩

theorem slot_down_spec : SourceRefines slot.down slotSpec.down slotR := by
  refine ⟨?_, ready_default rfl rfl⟩
  intro s a r
  cases e : s.down with
  | none =>
    exact ⟨none, s, _, by simp [stack.example.Slot.Insts.Fictionet_coreSourceDownU8.next, e]; rw [← e],
      ⟨by rw [← r.2, e], rfl⟩, r.1, e⟩
  | some x =>
    exact ⟨some x, { s with down := none }, _,
      by simp [stack.example.Slot.Insts.Fictionet_coreSourceDownU8.next, e, P.Insts.CoreOpsFunctionFnOnceTupleTDown.call_once,
        stack.Down.constructor],
      ⟨by rw [← r.2, e], rfl⟩, r.1, rfl⟩

theorem slot_refines : Refines slot slotSpec slotR where
  below := slot_below_spec
  above := slot_above_spec
  up := slot_up_spec
  down := slot_down_spec
  roomBelow s a r := ⟨_, rfl, by rw [is_none_spec, r.1]; rfl⟩
  roomAbove s a r := ⟨_, rfl, by rw [is_none_spec, r.2]; rfl⟩
  holdsUp s a r := ⟨_, rfl, by rw [is_some_spec, r.1]; rfl⟩
  holdsDown s a r := ⟨_, rfl, by rw [is_some_spec, r.2]; rfl⟩
  wake _ _ _ := rfl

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

/-- `Evens` under a `Slot`, joined by `From`. -/
abbrev two : Layer Two U8 U8 U8 U8 := evens.stack slot sameAdapter

/-- `two` under another `Slot`, joined by `Clear`. -/
abbrev three : Layer Three U8 U8 U8 U8 := two.stack slot clearAdapter

/-- `Evens` under a `Slot` refines the pair's spec. -/
theorem two_refines : Refines two twoSpec (stackR evensR slotR) :=
  stack_refines evens_refines slot_refines same_refines evens_laws slot_laws evens_progress
    slot_progress _

/-- The stack of three refines its spec: `stack_refines` again, with the
pair as the lower machine. -/
theorem three_refines : Refines three threeSpec (stackR (stackR evensR slotR) slotR) :=
  stack_refines two_refines slot_refines clear_refines two_laws slot_laws two_progress
    slot_progress _

/-! ## The translated uses of the stack -/

theorem below_spec {S : Type} (src : Source S (stack.Up U8)) (s : Three) (now : Time) (i : S) :
    stack.example.below src s now i = three.below.step src s now i := rfl

theorem above_spec {S : Type} (src : Source S (stack.Down U8)) (s : Three) (now : Time)
    (i : S) : stack.example.above src s now i = three.above.step src s now i := rfl

theorem up_spec (s : Three) : stack.example.up s = three.up.next s := rfl

theorem down_spec (s : Three) : stack.example.down s = three.down.next s := rfl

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

/-- The two machines' constructors, as constructors that may refuse. Neither
does. -/
def evensNew (_ : Unit) : Result (Option stack.example.Evens) := do
  let s ← stack.example.Evens.new
  ok (some s)

def slotNew (_ : Unit) : Result (Option stack.example.Slot) := do
  let s ← stack.example.Slot.new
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
bytes; going down, and into the top layer, because the adapter `Clear` clears
the lowest bit. -/
theorem three_layers_hold_evens {s₀ s : Three} (h₀ : stack.example.three = ok s₀)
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
    (r : stackR (stackR evensR slotR) slotR s a) (inv : threeSpec.Inv a) (hi : Rs i b)
    (step : stack.example.below src s now i = ok (w, s', i')) (quiet : w ≠ some now) :
    ∃ a', stackR (stackR evensR slotR) slotR s' a' ∧ w = threeSpec.wake a' ∧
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

#print axioms three_refines
#print axioms three_starts
#print axioms two_starts
#print axioms three_layers_hold_evens
#print axioms three_idle_step_rests

end Machines.Example
