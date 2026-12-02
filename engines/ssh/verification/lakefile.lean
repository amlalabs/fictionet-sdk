import Lake
open Lake DSL

-- The Aeneas translation (`cargo xtask aeneas engine-ssh`).
require coreProofs from "../../../core/verification"

package engineSsh where
  leanOptions := #[⟨`warningAsError, false⟩]

@[default_target] lean_lib FictionetEngineSsh
