module

public import FictionetLayerTcp.Groups.assemble_insert_loop
import Library
public import FictionetLayerTcp.Groups.assemble_Runs_add_at
public import FictionetLayerTcp.Groups.assemble_add_at
import all FictionetLayerTcp.Groups.assemble_Runs_add_at

@[expose] public section

/-! # `assemble::Runs::add_at`, the one place proofs read it

`Runs::add_at` delegates to `assemble::add_at` on `self.rows` and raises
`self.dropped` to `max(self.dropped, end)` whenever a non-empty interval
(`start < end`) could not be stored (`at = none`).

`runs_add_at_effect` states a run as `RunsAddAtRun`. This is the only file
that unfolds `assemble.Runs.add_at`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- What a run of `assemble::Runs::add_at` answers. -/
inductive RunsAddAtRun {E : Type _}
    (asMutInst : core.convert.AsMut E (Slice assemble.Run))
    (self : assemble.Runs E) (start stop : U64) :
    (Option Usize × assemble.Runs E) → Prop
  | dropped {s s1 : Slice assemble.Run} {back : Slice assemble.Run → E}
      {len : Usize} {dropped1 : U64}
      (asMut : asMutInst.as_mut self.rows = ok (s, back))
      (added : assemble.add_at s self.len start stop = ok ((none, len), s1))
      (nonEmpty : start < stop)
      (maxDropped : seq.max64 self.dropped stop = ok dropped1) :
      RunsAddAtRun asMutInst self start stop (none, { rows := back s1, len, dropped := dropped1 })
  | kept {s s1 : Slice assemble.Run} {back : Slice assemble.Run → E}
      {at_ : Option Usize} {len : Usize}
      (asMut : asMutInst.as_mut self.rows = ok (s, back))
      (added : assemble.add_at s self.len start stop = ok ((at_, len), s1))
      (notDropped : ¬ (at_.isNone = true ∧ start < stop)) :
      RunsAddAtRun asMutInst self start stop (at_, { self with rows := back s1, len })

/-- `assemble::Runs::add_at` answers `out` exactly when `RunsAddAtRun` says so. -/
theorem runs_add_at_effect {E : Type _}
    (asRefInst : core.convert.AsRef E (Slice assemble.Run))
    (asMutInst : core.convert.AsMut E (Slice assemble.Run))
    (self : assemble.Runs E) (start stop : U64)
    (out : Option Usize × assemble.Runs E) :
    assemble.Runs.add_at asRefInst asMutInst self start stop = ok out ↔
      RunsAddAtRun asMutInst self start stop out := by
  unfold assemble.Runs.add_at
  constructor
  · intro h
    obtain ⟨⟨s, back⟩, hmut, h1⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h1
    obtain ⟨ares, hadd, h2⟩ := Library.bind_ok_inv h1
    rcases ares with ⟨⟨at_, len⟩, s1⟩
    simp only [uncurry_apply_pair] at h2
    by_cases hdrop : at_.isNone = true ∧ start < stop
    · cases at_ with
      | none =>
        have hcond : (core.option.Option.is_none (none : Option Usize) &&
            decide (start < stop)) = true := by
          simp [core.option.Option.is_none, hdrop.2]
        simp only [hcond, ↓reduceIte] at h2
        obtain ⟨d1, hmax, hok⟩ := Library.bind_ok_inv h2
        cases Library.ok_inj hok
        exact .dropped hmut hadd hdrop.2 hmax
      | some _ =>
        simp at hdrop
    · have hcond : (core.option.Option.is_none at_ && decide (start < stop)) = false := by
        cases at_ with
        | none =>
          have hns : ¬ (start < stop) := fun hs => hdrop ⟨rfl, hs⟩
          simp [core.option.Option.is_none, hns]
        | some _ =>
          simp [core.option.Option.is_none]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h2
      cases Library.ok_inj h2
      exact .kept hmut hadd hdrop
  · intro run
    match run with
    | .dropped (asMut := hmut) (added := hadd) (nonEmpty := hlt) (maxDropped := hmax) =>
      rw [hmut, bind_ok]
      simp only [uncurry_apply_pair]
      rw [hadd, bind_ok]
      simp only [uncurry_apply_pair]
      have hcond : (core.option.Option.is_none (none : Option Usize) &&
          decide (start < stop)) = true := by
        simp [core.option.Option.is_none, hlt]
      simp only [hcond, ↓reduceIte, hmax, bind_ok]
    | .kept (at_ := at_) (asMut := hmut) (added := hadd) (notDropped := hnd) =>
      rw [hmut, bind_ok]
      simp only [uncurry_apply_pair]
      rw [hadd, bind_ok]
      simp only [uncurry_apply_pair]
      have hcond : (core.option.Option.is_none at_ && decide (start < stop)) = false := by
        cases at_ with
        | none =>
          have hns : ¬ (start < stop) := fun hs => hnd ⟨rfl, hs⟩
          simp [core.option.Option.is_none, hns]
        | some _ =>
          simp [core.option.Option.is_none]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]

end TcpEffect
