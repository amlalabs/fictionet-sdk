import Lake
open Lake DSL

-- Every protocol's `layout!` structs, each proved from its field list by
-- `layout_record` over its translation. A leaf package: nothing requires it,
-- so the protocol translations it requires add no dependency elsewhere.
require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from ".."
require wirePrelude from "../prelude"
require codecMeaning from "../meaning"
require protoDns from "../../../protocols/dns/verification"
require protoLink from "../../../protocols/link/verification"
require protoQuic from "../../../protocols/quic/verification"
require protoSsh from "../../../protocols/ssh/verification"
require protoTls from "../../../protocols/tls/verification"

package codecLayouts where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib Layouts where
  globs := #[.andSubmodules `Layouts]
