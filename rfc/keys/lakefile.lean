import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require protoCharsetsSpec from "../charsets"
require asn1Spec from "../asn1"

package protoKeysSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib KeysSpec where
  globs := #[.andSubmodules `Keys.Spec]

@[default_target] lean_lib KeysFacts where
  globs := #[.andSubmodules `Keys.Facts]

@[default_target] lean_lib KeysWitnesses where
  globs := #[.andSubmodules `Keys.Witnesses]
