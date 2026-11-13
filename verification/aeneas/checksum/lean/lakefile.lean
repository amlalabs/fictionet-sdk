import Lake
open Lake DSL

require aeneas from "../../../../../../../../tools/aeneas/backends/lean"
require ip_verification from "../../../packet-udp/lean"

package checksumProofs where
  packagesDir := "../../../../../../../../tools/aeneas/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

lean_lib Checksum
@[default_target] lean_lib Proofs
