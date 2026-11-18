import Lake
open Lake DSL

package aauth where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib AAuth
