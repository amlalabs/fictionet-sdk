import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas/backends/lean"
require enginesShared from "../../shared/verification"

package tcpProofs where
  packagesDir := "/home/souvik/tools/aeneas/backends/lean/.lake/packages"

lean_lib Spec
@[default_target] lean_lib Proofs
