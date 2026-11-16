import Lake
open Lake DSL

package httpEngineProofs where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib Spec
