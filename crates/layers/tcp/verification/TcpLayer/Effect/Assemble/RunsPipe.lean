module

public import FictionetLayerTcp.Groups.assemble_hole_pipe
import Library
public import FictionetLayerTcp.Groups.assemble_Runs_pipe
public import FictionetLayerTcp.Groups.assemble_pipe_loop
import all FictionetLayerTcp.Groups.assemble_Runs_pipe

@[expose] public section

/-! # `assemble::Runs::pipe`, the one place proofs read it

`Runs::pipe` borrows `self.rows` via `AsRef` and delegates to `assemble::pipe`
over `self.len`, `una`, `max`, `edge`, and `rxt`.

`runs_pipe_effect` states a run as `RunsPipeRun`. This is the only file that
unfolds `assemble.Runs.pipe`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- What a run of `assemble::Runs::pipe` answers. -/
inductive RunsPipeRun {E : Type _}
    (asRefInst : core.convert.AsRef E (Slice assemble.Run))
    (self : assemble.Runs E) (una max edge rxt : U64) :
    U64 → Prop
  | mk {s : Slice assemble.Run} {out : U64}
      (asRef : asRefInst.as_ref self.rows = ok s)
      (pipe : assemble.pipe s self.len una max edge rxt = ok out) :
      RunsPipeRun asRefInst self una max edge rxt out

/-- `assemble::Runs::pipe` borrows `self.rows` via `as_ref` and runs `assemble::pipe`. -/
theorem runs_pipe_eq {E : Type _}
    (asRefInst : core.convert.AsRef E (Slice assemble.Run))
    (asMutInst : core.convert.AsMut E (Slice assemble.Run))
    (self : assemble.Runs E) (una max edge rxt : U64) :
    assemble.Runs.pipe asRefInst asMutInst self una max edge rxt =
      (do
        let s ← asRefInst.as_ref self.rows
        assemble.pipe s self.len una max edge rxt) := by
  unfold assemble.Runs.pipe
  rfl

/-- `assemble::Runs::pipe` answers `out` exactly when `RunsPipeRun` says so. -/
theorem runs_pipe_effect {E : Type _}
    (asRefInst : core.convert.AsRef E (Slice assemble.Run))
    (asMutInst : core.convert.AsMut E (Slice assemble.Run))
    (self : assemble.Runs E) (una max edge rxt out : U64) :
    assemble.Runs.pipe asRefInst asMutInst self una max edge rxt = ok out ↔
      RunsPipeRun asRefInst self una max edge rxt out := by
  rw [runs_pipe_eq]
  constructor
  · intro h
    obtain ⟨s, href, hpipe⟩ := Library.bind_ok_inv h
    exact .mk href hpipe
  · intro run
    match run with
    | .mk (asRef := href) (pipe := hpipe) =>
      rw [href, bind_ok, hpipe]

end TcpEffect
