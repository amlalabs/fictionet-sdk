import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas/backends/lean"
require enginesShared from "../shared"

package dnsProofs where
  packagesDir := "/home/souvik/tools/aeneas/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

lean_lib Spec
lean_lib Slots
lean_lib Authority
lean_lib Resolver
@[default_target] lean_lib Proofs
