import Lake
open Lake DSL

-- The proofs that the translated `core/src/routes.rs` meets the
-- `AddressesRoutes` spec's `ImplementationObligations`.
require coreProofs from ".."
require addressesRoutesSpec from "../address-spec"
require codecProofs from "../../../codec/verification"

package routesProofs where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib RoutesBasic

@[default_target] lean_lib RoutesAddress

@[default_target] lean_lib RoutesHost4

@[default_target] lean_lib RoutesTable

@[default_target] lean_lib RoutesRouter

@[default_target] lean_lib RoutesFacts

@[default_target] lean_lib RoutesAccessors

@[default_target] lean_lib RoutesNode6

@[default_target] lean_lib RoutesNode6Lists

@[default_target] lean_lib RoutesNode6Model

@[default_target] lean_lib RoutesConformance

@[default_target] lean_lib RoutesStructural
