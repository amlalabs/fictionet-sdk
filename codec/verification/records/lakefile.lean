import Lake
open Lake DSL

-- What protocol crates' `layout!` records read, from the record theorem
-- and each record's field list. A package of its own, since it requires
-- both the codec meaning library and the protocol crates' translations.
require aeneas from "/home/souvik/tools/aeneas-xcrate/backends/lean"
require coreProofs from "../../../core/verification"
require codecProofs from ".."
require wirePrelude from "../prelude"
require codecMeaning from "../meaning"
require protoLink from "../../../protocols/link/verification"
require protoSsh from "../../../protocols/ssh/verification"
require protoModbus from "../../../protocols/modbus/verification"

package codecRecords where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib Records where
  globs := #[.andSubmodules `Records]
