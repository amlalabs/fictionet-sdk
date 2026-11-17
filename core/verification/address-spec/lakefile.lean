import Lake
open Lake DSL

require wirePrelude from "../../../codec/verification/prelude"

package addressesRoutesSpec where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib AddressesRoutes where
  globs := #[.andSubmodules `AddressesRoutes]
