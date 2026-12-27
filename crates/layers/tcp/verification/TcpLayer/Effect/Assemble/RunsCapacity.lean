module

public import FictionetLayerTcp.Groups.assemble_Runs_capacity
import all FictionetLayerTcp.Groups.assemble_Runs_capacity

@[expose] public section

/-! # `assemble::Runs::capacity`, the one place proofs read it

`Runs::capacity` views the table's backing storage through `AsRef` and returns
its slice length. `runs_capacity_eq` is the only proof that unfolds
`assemble.Runs.capacity`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Runs::capacity` reads `self.rows` via `as_ref` and answers its length. -/
theorem runs_capacity_eq {E : Type _}
    (rInst : core.convert.AsRef E (Slice assemble.Run))
    (mInst : core.convert.AsMut E (Slice assemble.Run))
    (self : assemble.Runs E) :
    assemble.Runs.capacity rInst mInst self =
      (do
        let s ← rInst.as_ref self.rows
        ok (Slice.len s)) := by
  unfold assemble.Runs.capacity
  rfl

end TcpEffect
