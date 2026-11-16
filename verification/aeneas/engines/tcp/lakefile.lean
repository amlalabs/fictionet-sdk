import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas-xcrate/backends/lean"
require enginesShared from "../shared"

package tcpProofs where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"

lean_lib Spec
@[default_target] lean_lib Proofs
