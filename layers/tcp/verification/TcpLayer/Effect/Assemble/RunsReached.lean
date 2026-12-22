module

public import FictionetLayerTcp.Groups.assemble_reached_loop
import Library
public import FictionetLayerTcp.Groups.assemble_Runs_reached
import all FictionetLayerTcp.Groups.assemble_Runs_reached

@[expose] public section

/-! # `assemble::Runs::reached`, the one place proofs read it

`Runs::reached` borrows `self.rows` mutably, runs `assemble::reached` from
`next`, writes the updated slice back, and returns the contiguous frontier and
updated `Runs`.

`runs_reached_effect` states a run as `RunsReachedRun`. This is the only file
that unfolds `assemble.Runs.reached`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- What a run of `assemble::Runs::reached` answers. -/
inductive RunsReachedRun {E : Type _}
    (asMutInst : core.convert.AsMut E (Slice assemble.Run))
    (self : assemble.Runs E) (next : U64) :
    (U64 × assemble.Runs E) → Prop
  | mk {s s1 : Slice assemble.Run} {back : Slice assemble.Run → E}
      {end_ : U64} {len : Usize}
      (asMut : asMutInst.as_mut self.rows = ok (s, back))
      (reached : assemble.reached s self.len next = ok ((end_, len), s1)) :
      RunsReachedRun asMutInst self next (end_, { self with rows := back s1, len })

/-- `assemble::Runs::reached` answers `out` exactly when `RunsReachedRun` says so. -/
theorem runs_reached_effect {E : Type _}
    (asRefInst : core.convert.AsRef E (Slice assemble.Run))
    (asMutInst : core.convert.AsMut E (Slice assemble.Run))
    (self : assemble.Runs E) (next : U64)
    (out : U64 × assemble.Runs E) :
    assemble.Runs.reached asRefInst asMutInst self next = ok out ↔
      RunsReachedRun asMutInst self next out := by
  unfold assemble.Runs.reached
  constructor
  · intro h
    obtain ⟨⟨s, back⟩, hmut, h1⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h1
    obtain ⟨rres, hreach, hok⟩ := Library.bind_ok_inv h1
    rcases rres with ⟨⟨end_, len⟩, s1⟩
    simp only [uncurry_apply_pair] at hok
    cases Library.ok_inj hok
    exact .mk hmut hreach
  · intro run
    match run with
    | .mk (asMut := hmut) (reached := hreach) =>
      rw [hmut, bind_ok]
      simp only [uncurry_apply_pair]
      rw [hreach, bind_ok]
      simp only [uncurry_apply_pair]

end TcpEffect
