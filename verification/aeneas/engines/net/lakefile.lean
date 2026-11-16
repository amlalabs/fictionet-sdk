import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas/backends/lean"
require enginesShared from "../shared"

package netProofs where
  packagesDir := "/home/souvik/tools/aeneas/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib Proofs
