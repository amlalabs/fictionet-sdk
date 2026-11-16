import Lake
open Lake DSL

package quicEndpointSpec where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib Spec
