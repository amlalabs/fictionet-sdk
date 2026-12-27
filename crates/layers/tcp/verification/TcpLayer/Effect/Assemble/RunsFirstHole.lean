module

public import FictionetLayerTcp.Groups.assemble_first_hole_loop
import Library
public import FictionetLayerTcp.Groups.assemble_Runs_first_hole
import all FictionetLayerTcp.Groups.assemble_Runs_first_hole

@[expose] public section

/-! # `assemble::Runs::first_hole`, the one place proofs read it

`Runs::first_hole` borrows `self.rows` via `AsRef` and delegates to
`assemble::first_hole` over `self.len`.

`runs_first_hole_effect` states a run as `RunsFirstHoleRun`. This is the only
file that unfolds `assemble.Runs.first_hole`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- What a run of `assemble::Runs::first_hole` answers. -/
inductive RunsFirstHoleRun {E : Type _}
    (asRefInst : core.convert.AsRef E (Slice assemble.Run))
    (self : assemble.Runs E) (from_ max : U64) :
    (U64 × U64) → Prop
  | mk {s : Slice assemble.Run} {out : U64 × U64}
      (asRef : asRefInst.as_ref self.rows = ok s)
      (hole : assemble.first_hole s self.len from_ max = ok out) :
      RunsFirstHoleRun asRefInst self from_ max out

/-- `assemble::Runs::first_hole` borrows `self.rows` via `as_ref` and runs `assemble::first_hole`. -/
theorem runs_first_hole_eq {E : Type _}
    (asRefInst : core.convert.AsRef E (Slice assemble.Run))
    (asMutInst : core.convert.AsMut E (Slice assemble.Run))
    (self : assemble.Runs E) (from_ max : U64) :
    assemble.Runs.first_hole asRefInst asMutInst self from_ max =
      (do
        let s ← asRefInst.as_ref self.rows
        assemble.first_hole s self.len from_ max) := by
  unfold assemble.Runs.first_hole
  rfl

/-- `assemble::Runs::first_hole` answers `out` exactly when `RunsFirstHoleRun` says so. -/
theorem runs_first_hole_effect {E : Type _}
    (asRefInst : core.convert.AsRef E (Slice assemble.Run))
    (asMutInst : core.convert.AsMut E (Slice assemble.Run))
    (self : assemble.Runs E) (from_ max : U64)
    (out : U64 × U64) :
    assemble.Runs.first_hole asRefInst asMutInst self from_ max = ok out ↔
      RunsFirstHoleRun asRefInst self from_ max out := by
  rw [runs_first_hole_eq]
  constructor
  · intro h
    obtain ⟨s, href, hhole⟩ := Library.bind_ok_inv h
    exact .mk href hhole
  · intro run
    match run with
    | .mk (asRef := href) (hole := hhole) =>
      rw [href, bind_ok, hhole]

end TcpEffect
