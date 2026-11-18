import Lake
open Lake DSL

-- What each codec parser and emitter reads and writes, in the wire
-- prelude's terms, proved over codec's translation. A package of its own,
-- so codec's proofs and the crates that require them are unchanged.
require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from ".."
require simdSpec from "../../../simd/verification/spec"
require wirePrelude from "../prelude"

package codecMeaning where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib CodecMeaning where
  globs := #[.andSubmodules `CodecMeaning]
