import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas-xcrate/backends/lean"
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"

package protoQuic where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoQuic
lean_lib Feed
@[default_target] lean_lib QuicVarint
