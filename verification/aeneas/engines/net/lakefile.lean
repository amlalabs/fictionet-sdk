import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas/backends/lean"

package netProofs where
  packagesDir := "/home/souvik/tools/aeneas/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

lean_lib FictionetEngines
@[default_target] lean_lib Proofs
