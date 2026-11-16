import Lake
open Lake DSL

package http2Spec where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib Spec
