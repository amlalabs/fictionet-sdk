import Lake
open Lake DSL

require aeneas from "../../.aeneas-lean"
require ip_verification from "../../../packet-udp/lean"

package checksumProofs where
  packagesDir := "../../.aeneas-lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

lean_lib Checksum where
  roots := #[`Checksum.Funs]
  globs := #[.one `Checksum.Types, .one `Checksum.FunsExternal, .one `Checksum.Funs]
@[default_target] lean_lib Proofs
