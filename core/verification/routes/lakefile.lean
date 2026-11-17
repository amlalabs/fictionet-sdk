import Lake
open Lake DSL

-- The proofs that the translated `core/src/routes.rs` meets the
-- `AddressesRoutes` spec's `ImplementationObligations`.
require coreProofs from ".."
require addressesRoutesSpec from "../address-spec"

package routesProofs where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"

@[default_target] lean_lib RoutesBasic

@[default_target] lean_lib RoutesAddress

@[default_target] lean_lib RoutesHost4

@[default_target] lean_lib RoutesTable

@[default_target] lean_lib RoutesRouter
