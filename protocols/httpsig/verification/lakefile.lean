import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))

package protoHttpsig where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoHttpsig
@[default_target] lean_lib StructuredFields where
  globs := #[.andSubmodules `StructuredFields]
@[default_target] lean_lib SignatureBase where
  globs := #[.andSubmodules `SignatureBase]
