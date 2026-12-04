import Lake
open Lake DSL

-- The Aeneas translation (`cargo xtask aeneas engine-http3`).
require core from "../../../base/core/verification"
require protoQpack from "../../../protocols/qpack/verification"

package engineHttp3 where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetEngineHttp3 where
  srcDir := "generated"
