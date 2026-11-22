import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))

require fictionetSimd from "../../../simd/verification"
require simdSpec from "../../../simd/verification/spec"
require jsonProtoSpec from "../../../rfc/json"

package jsonProtoTranslation where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib FictionetProtoJson

-- The proofs that the translated codecs meet `rfc/json`.
@[default_target] lean_lib JsonProofs where
  globs := #[.submodules `JsonProofs]
