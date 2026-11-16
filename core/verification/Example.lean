module
public import Settle
public import ExampleSpec
@[expose] public section

/-! `settle_refines` applied to two small machines translated with the crate
(`core/src/settle/example.rs`), with the specs in `ExampleSpec.lean`. Main
has no real pair of machines yet, so these two stand in. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines.Example

abbrev evensSM := settle.example.Evens.Insts.Fictionet_coreSMU8
abbrev evensOut := settle.example.Evens.Insts.Fictionet_coreSourceU8
abbrev slotSM := settle.example.Slot.Insts.Fictionet_coreSMU8
abbrev slotOut := settle.example.Slot.Insts.Fictionet_coreSourceU8

theorem evens_refines :
    Refines evensSM evensOut evensSpec (fun s a => s.held = a.held) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro s a r
    exact ⟨s.held, ⟨none⟩, { a with said := a.said ++ a.held.toList, held := none },
      rfl, ⟨r, rfl⟩, rfl⟩
  · intro s a r
    refine ⟨_, rfl, fun n hn => ⟨s, a, rfl, ?_, r⟩⟩
    simp [Array.to_slice] at hn
    simp [hn]
    exact Gives.nil _
  · intro I B src O Rs hs now s a i b r hi
    cases e : s.held with
    | some x =>
      refine ⟨none, s, i, [], a, b, ?_, Gives.nil _, hi, Or.inl ⟨rfl, rfl⟩, r, ?_⟩
      · simp [settle.example.Evens.Insts.Fictionet_coreSMU8.step, e]
      · intro _ h; cases h
    | none =>
      obtain ⟨o, i', b', eo, g, hi'⟩ := hs.next i b hi
      cases o with
      | none =>
        refine ⟨none, s, i', [], a, b', ?_, Gives.none g (Gives.nil _), hi',
          Or.inl ⟨rfl, rfl⟩, r, ?_⟩
        · simp [settle.example.Evens.Insts.Fictionet_coreSMU8.step, e, eo]
        · intro _ h; cases h
      | some x =>
        have ha : a.held = none := r ▸ e
        by_cases ev : (x &&& 1#u8) = 0#u8
        · refine ⟨some now, ⟨some x⟩, i', [x], keepEven a x, b', ?_,
            Gives.some g (Gives.nil _), hi', Or.inr ⟨x, rfl, ha, rfl⟩, by simp [keepEven, ev],
            fun h => absurd h (by simp)⟩
          simp [settle.example.Evens.Insts.Fictionet_coreSMU8.step, e, eo, lift, ev]
        · refine ⟨some now, s, i', [x], keepEven a x, b', ?_,
            Gives.some g (Gives.nil _), hi', Or.inr ⟨x, rfl, ha, rfl⟩,
            by simp [keepEven, ev, e], fun h => absurd h (by simp)⟩
          simp [settle.example.Evens.Insts.Fictionet_coreSMU8.step, e, eo, lift, ev]

theorem slot_refines :
    Refines slotSM slotOut slotSpec (fun s a => s.held = a.held) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro s a r
    exact ⟨s.held, ⟨none⟩, { a with said := a.said ++ a.held.toList, held := none },
      rfl, ⟨r, rfl⟩, rfl⟩
  · intro s a r
    refine ⟨_, rfl, fun n hn => ⟨s, a, rfl, ?_, r⟩⟩
    simp [Array.to_slice] at hn
    simp [hn]
    exact Gives.nil _
  · intro I B src O Rs hs now s a i b r hi
    cases e : s.held with
    | some x =>
      refine ⟨none, s, i, [], a, b, ?_, Gives.nil _, hi, Or.inl ⟨rfl, rfl⟩, r, ?_⟩
      · simp [settle.example.Slot.Insts.Fictionet_coreSMU8.step, e]
      · intro _ h; cases h
    | none =>
      obtain ⟨o, i', b', eo, g, hi'⟩ := hs.next i b hi
      cases o with
      | none =>
        refine ⟨none, s, i', [], a, b', ?_, Gives.none g (Gives.nil _), hi',
          Or.inl ⟨rfl, rfl⟩, r, ?_⟩
        · simp [settle.example.Slot.Insts.Fictionet_coreSMU8.step, e, eo]
        · intro _ h; cases h
      | some x =>
        have ha : a.held = none := r ▸ e
        refine ⟨some now, ⟨some x⟩, i', [x], { a with heard := a.heard ++ [x], held := some x },
          b', ?_, Gives.some g (Gives.nil _), hi', Or.inr ⟨x, rfl, ha, rfl⟩, rfl,
          fun h => absurd h (by simp)⟩
        simp [settle.example.Slot.Insts.Fictionet_coreSMU8.step, e, eo]

/-- The two machines stepped by `settle` refine the pair's spec, and that
spec keeps its laws. -/
theorem evens_slot_refines :
    Refines (settleSM evensSM evensOut slotSM) (settleOut slotOut) (evensSpec.over slotSpec)
      (fun s a => s.1.held = a.1.held ∧ s.2.held = a.2.held) ∧
    (evensSpec.over slotSpec).Laws :=
  settle_refines evens_refines slot_refines evens_laws slot_laws (fun _ h => h)

end Machines.Example
