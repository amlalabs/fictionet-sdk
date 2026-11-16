import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas-xcrate/backends/lean"
require coreProofs from "../../core/verification"

package codecProofs where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"

lean_lib FictionetCodec

lean_lib Library

@[default_target] lean_lib Proofs

@[default_target] lean_lib Driver
