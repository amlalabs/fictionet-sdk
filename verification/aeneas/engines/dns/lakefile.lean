import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas/backends/lean"

package dnsProofs where
  packagesDir := "/home/souvik/tools/aeneas/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

lean_lib FictionetDns
lean_lib Spec
@[default_target] lean_lib Proofs
