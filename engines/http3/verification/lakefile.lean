import Lake
open Lake DSL

-- The Aeneas translation (`cargo xtask aeneas engine-http3`).
require coreProofs from "../../../core/verification"
require protoQpack from "../../../protocols/qpack/verification"

package engineHttp3 where
  leanOptions := #[⟨`warningAsError, false⟩]

@[default_target] lean_lib FictionetEngineHttp3
