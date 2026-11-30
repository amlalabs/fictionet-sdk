import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require wirePrelude from "../../codec/verification/prelude"
require addressesRoutesSpec from "../../core/verification/address-spec"

package linkSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib LinkSpec where
  globs := #[.andSubmodules `Link.Spec]

@[default_target] lean_lib LinkFacts where
  globs := #[.andSubmodules `Link.Facts]

@[default_target] lean_lib LinkWitnesses where
  globs := #[.andSubmodules `Link.Witnesses]
