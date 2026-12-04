import Lake
open Lake DSL

-- The Aeneas translation (`cargo xtask aeneas engine-ssh`).
require core from "../../../base/core/verification"

package engineSsh where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetEngineSsh where
  srcDir := "generated"
