import Lake
open Lake DSL

package tlsSpec where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib Spec
