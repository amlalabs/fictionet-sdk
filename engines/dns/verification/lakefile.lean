import Lake
open Lake DSL

-- The Aeneas translation (`cargo xtask aeneas engine-dns`).
require core from "../../../base/core/verification"
require codec from "../../../base/codec/verification"
require pz from "../../../base/pz/verification"
require protoDns from "../../../protocols/dns/verification"
require protoDomainNames from "../../../protocols/domain-names/verification"
require rfcDns from "../../../rfc/dns"

package engineDns where
  leanOptions := #[⟨`warningAsError, true⟩]

-- Hand-written DNS proofs, organized under the six role folders.
@[default_target] lean_lib DnsEngine where
  globs := #[.submodules `DnsEngine]

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetEngineDns where
  srcDir := "generated"
