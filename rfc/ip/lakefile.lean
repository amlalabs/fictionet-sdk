import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require wirePrelude from "../../codec/verification/prelude"
require addressesRoutesSpec from "../../core/verification/address-spec"

package protoIpSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib IpSpec where
  globs := #[.andSubmodules `Ip.Spec]

@[default_target] lean_lib IpFacts where
  globs := #[.andSubmodules `Ip.Facts]

@[default_target] lean_lib IpWitnesses where
  globs := #[.andSubmodules `Ip.Witnesses]
