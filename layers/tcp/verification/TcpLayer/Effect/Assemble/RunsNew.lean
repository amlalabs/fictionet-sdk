module

public import FictionetLayerTcp.Groups.assemble_Runs_new

@[expose] public section

/-! # `Runs::new`, the one place proofs read it

`Runs::new` builds an empty run table backed by `rows`, with length `0` and
dropped boundary `0`. `runs_new_eq` is the only proof that unfolds
`assemble.Runs.new`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The empty run table backed by `rows`. -/
def runsNew {E : Type _} (rows : E) : assemble.Runs E :=
  { rows, len := 0#usize, dropped := 0#u64 }

/-- `Runs::new` returns `runsNew rows` with no failure. -/
theorem runs_new_eq {E : Type _}
    (rInst : core.convert.AsRef E (Slice assemble.Run))
    (mInst : core.convert.AsMut E (Slice assemble.Run))
    (rows : E) :
    assemble.Runs.new rInst mInst rows = ok (runsNew rows) := by
  unfold assemble.Runs.new runsNew
  rfl

end TcpEffect
