import Lake
open Lake DSL

require wirePrelude from "../../../codec/verification/prelude"

package addressesRoutesSpec where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib AddressesRoutes where
  globs := #[.andSubmodules `AddressesRoutes]

@[default_target] lean_lib StackBoundary

@[default_target] lean_lib AddressView
