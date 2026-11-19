import Lake
open Lake DSL

require jsonProtoTranslation from ".."

package jsonProtoSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib JsonProtoSpec where
  globs := #[.submodules `JsonProtoSpec]
