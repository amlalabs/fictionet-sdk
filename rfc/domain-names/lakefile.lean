import Lake
open Lake DSL

require wirePrelude from "../../codec/verification/prelude"

package domainNamesSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib DomainNames

@[default_target] lean_lib DomainNamesSatisfiable

@[default_target] lean_lib DomainNamesDoNothing
