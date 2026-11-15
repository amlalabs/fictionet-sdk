import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas/backends/lean"

package quicEndpointProofs where
  packagesDir := "/home/souvik/tools/aeneas/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

lean_lib Spec
lean_lib FictionetEngines
@[default_target] lean_lib Proofs
