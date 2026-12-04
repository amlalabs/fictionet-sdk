import Lake
open Lake DSL

-- The Aeneas translation (`cargo xtask aeneas engine-modbus`).
require core from "../../../base/core/verification"

package engineModbus where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetEngineModbus where
  srcDir := "generated"
