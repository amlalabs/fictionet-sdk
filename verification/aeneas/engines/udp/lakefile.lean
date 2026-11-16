import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas/backends/lean"

package udpProofs where
  packagesDir := "/home/souvik/tools/aeneas/backends/lean/.lake/packages"

lean_lib FictionetEngines where
  srcDir := ".."
lean_lib Spec
@[default_target] lean_lib Proofs
