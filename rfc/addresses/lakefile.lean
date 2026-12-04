import Lake
open Lake DSL

require rfcPrelude from "../prelude"

package rfcAddresses where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib AddressesRoutes where
  globs := #[.andSubmodules `AddressesRoutes]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib rfcAddressesModules where
  roots := #[
    `StackBoundary,
    `AddressView]

