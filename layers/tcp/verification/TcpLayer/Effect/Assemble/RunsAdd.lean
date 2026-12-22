module

public import FictionetLayerTcp.Groups.assemble_Runs_add
import Library
import all FictionetLayerTcp.Groups.assemble_Runs_add

@[expose] public section

/-! # `assemble::Runs::add`, the one place proofs read it

`Runs::add` calls `Runs::add_at` and returns whether a slot was stored
(`o.isSome`) alongside the updated `Runs`.

`runs_add_effect` states a run as `RunsAddRun`. This is the only file that
unfolds `assemble.Runs.add`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- What a run of `assemble::Runs::add` answers. -/
inductive RunsAddRun {E : Type _}
    (asRefInst : core.convert.AsRef E (Slice assemble.Run))
    (asMutInst : core.convert.AsMut E (Slice assemble.Run))
    (self : assemble.Runs E) (start stop : U64) :
    (Bool × assemble.Runs E) → Prop
  | mk {at_ : Option Usize} {self1 : assemble.Runs E}
      (addAt : assemble.Runs.add_at asRefInst asMutInst self start stop = ok (at_, self1)) :
      RunsAddRun asRefInst asMutInst self start stop (at_.isSome, self1)

/-- `assemble::Runs::add` answers `out` exactly when `RunsAddRun` says so. -/
theorem runs_add_effect {E : Type _}
    (asRefInst : core.convert.AsRef E (Slice assemble.Run))
    (asMutInst : core.convert.AsMut E (Slice assemble.Run))
    (self : assemble.Runs E) (start stop : U64)
    (out : Bool × assemble.Runs E) :
    assemble.Runs.add asRefInst asMutInst self start stop = ok out ↔
      RunsAddRun asRefInst asMutInst self start stop out := by
  unfold assemble.Runs.add
  constructor
  · intro h
    obtain ⟨⟨at_, self1⟩, hadd, hok⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair, core.option.Option.is_some] at hok
    cases Library.ok_inj hok
    exact .mk hadd
  · intro run
    match run with
    | .mk (addAt := hadd) =>
      rw [hadd, bind_ok]
      simp only [uncurry_apply_pair, core.option.Option.is_some]

end TcpEffect
