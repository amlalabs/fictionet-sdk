import Lake
open Lake DSL

package ipSpec where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib Spec
