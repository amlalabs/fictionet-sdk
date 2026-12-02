import Lake
open Lake DSL

require wirePrelude from "../../../codec/verification/prelude"

package addressesRoutesSpec where
  leanOptions := #[⟨`warningAsError, false⟩]

@[default_target] lean_lib AddressesRoutes where
  globs := #[.andSubmodules `AddressesRoutes]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib addressesRoutesSpecModules where
  roots := #[
    `StackBoundary,
    `AddressView]

