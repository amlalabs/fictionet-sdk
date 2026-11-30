import Lake
open Lake DSL

require wirePrelude from "../../codec/verification/prelude"

package domainNamesSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib DomainNamesSpec where
  globs := #[.andSubmodules `DomainNames.Spec]

@[default_target] lean_lib DomainNamesFacts where
  globs := #[.andSubmodules `DomainNames.Facts]

@[default_target] lean_lib DomainNamesWitnesses where
  globs := #[.andSubmodules `DomainNames.Witnesses]
