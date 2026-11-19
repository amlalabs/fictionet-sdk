import Lake
open Lake DSL

require coreProofs from "../../core/verification"

package fullStack where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FullStack where
  globs := #[.andSubmodules `FullStack]
