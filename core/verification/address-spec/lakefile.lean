import Lake
open Lake DSL

require wirePrelude from "../../../codec/verification/prelude"

package addressesRoutesSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib AddressesRoutes where
  globs := #[.andSubmodules `AddressesRoutes]

@[default_target] lean_lib StackBoundary

@[default_target] lean_lib AddressView
