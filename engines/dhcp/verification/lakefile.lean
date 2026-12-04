import Lake
open Lake DSL

-- The Aeneas translation (`cargo xtask aeneas engine-dhcp`).
require core from "../../../base/core/verification"
require protoDhcp from "../../../protocols/dhcp/verification"
require rfcDhcp from "../../../rfc/dhcp"

package engineDhcp where
  leanOptions := #[⟨`warningAsError, true⟩]

-- Hand-written DHCP proofs sorted into Record, Effect, Inv, Lemmas, Step and Top.
@[default_target] lean_lib DhcpEngine where
  globs := #[.submodules `DhcpEngine]

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetEngineDhcp where
  srcDir := "generated"
