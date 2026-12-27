module

public import FictionetLayerTcp.Groups.assemble_Runs_clear
import all FictionetLayerTcp.Groups.assemble_Runs_clear

@[expose] public section

/-! # `assemble::Runs::clear`, the one place proofs read it

`Runs::clear` drops every held run: the run count and dropped-octet count go
to zero while the backing storage is kept. `runs_clear_eq` is the only proof
that unfolds `assemble.Runs.clear`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Runs::clear` zeroes `len` and `dropped` and keeps `rows`. -/
theorem runs_clear_eq {E : Type _}
    (rInst : core.convert.AsRef E (Slice assemble.Run))
    (mInst : core.convert.AsMut E (Slice assemble.Run))
    (self : assemble.Runs E) :
    assemble.Runs.clear rInst mInst self =
      ok { self with len := 0#usize, dropped := 0#u64 } := by
  unfold assemble.Runs.clear
  rfl

end TcpEffect
