module

public import FictionetLayerTcp.Groups.assemble_lost_edge_loop
import Library
public import FictionetLayerTcp.Groups.assemble_Runs_lost_edge
import all FictionetLayerTcp.Groups.assemble_Runs_lost_edge

@[expose] public section

/-! # `assemble::Runs::lost_edge`, the one place proofs read it

`Runs::lost_edge` borrows `self.rows` via `AsRef` and delegates to
`assemble::lost_edge` over `self.len`, `mss`, and `self.dropped`.

`runs_lost_edge_effect` states a run as `RunsLostEdgeRun`. This is the only
file that unfolds `assemble.Runs.lost_edge`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- What a run of `assemble::Runs::lost_edge` answers. -/
inductive RunsLostEdgeRun {E : Type _}
    (asRefInst : core.convert.AsRef E (Slice assemble.Run))
    (self : assemble.Runs E) (mss : U64) :
    U64 → Prop
  | mk {s : Slice assemble.Run} {out : U64}
      (asRef : asRefInst.as_ref self.rows = ok s)
      (edge : assemble.lost_edge s self.len mss self.dropped = ok out) :
      RunsLostEdgeRun asRefInst self mss out

/-- `assemble::Runs::lost_edge` borrows `self.rows` via `as_ref` and runs `assemble::lost_edge`. -/
theorem runs_lost_edge_eq {E : Type _}
    (asRefInst : core.convert.AsRef E (Slice assemble.Run))
    (asMutInst : core.convert.AsMut E (Slice assemble.Run))
    (self : assemble.Runs E) (mss : U64) :
    assemble.Runs.lost_edge asRefInst asMutInst self mss =
      (do
        let s ← asRefInst.as_ref self.rows
        assemble.lost_edge s self.len mss self.dropped) := by
  unfold assemble.Runs.lost_edge
  rfl

/-- `assemble::Runs::lost_edge` answers `out` exactly when `RunsLostEdgeRun` says so. -/
theorem runs_lost_edge_effect {E : Type _}
    (asRefInst : core.convert.AsRef E (Slice assemble.Run))
    (asMutInst : core.convert.AsMut E (Slice assemble.Run))
    (self : assemble.Runs E) (mss out : U64) :
    assemble.Runs.lost_edge asRefInst asMutInst self mss = ok out ↔
      RunsLostEdgeRun asRefInst self mss out := by
  rw [runs_lost_edge_eq]
  constructor
  · intro h
    obtain ⟨s, href, hedge⟩ := Library.bind_ok_inv h
    exact .mk href hedge
  · intro run
    match run with
    | .mk (asRef := href) (edge := hedge) =>
      rw [href, bind_ok, hedge]

end TcpEffect
