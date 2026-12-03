import Lake
open Lake DSL

-- The Aeneas translation (`cargo xtask aeneas engine-modbus`).
require coreProofs from "../../../core/verification"

package engineModbus where
  leanOptions := #[⟨`warningAsError, false⟩]

@[default_target] lean_lib FictionetEngineModbus
