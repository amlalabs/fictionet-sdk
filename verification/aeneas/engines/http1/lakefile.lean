import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas/backends/lean"

package httpEngineProofs where
  packagesDir := "/home/souvik/tools/aeneas/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

lean_lib FictionetEngines where
  srcDir := ".."
@[default_target] lean_lib Spec
@[default_target] lean_lib Proofs
