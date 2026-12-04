import Lake
open Lake DSL

-- The Aeneas translation (`cargo xtask aeneas engine-mptcp`).
require codec from "../../../base/codec/verification"
require protoMptcp from "../../../protocols/mptcp/verification"
require protoTcp from "../../../protocols/tcp/verification"

package engineMptcp where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetEngineMptcp where
  srcDir := "generated"
