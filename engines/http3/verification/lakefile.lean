import Lake
open Lake DSL

package httpThreeSpec where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib Spec
