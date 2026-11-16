import Lake
open Lake DSL

package addressesRoutesSpec where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib AddressesRoutes
