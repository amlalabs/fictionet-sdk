import Lake
open Lake DSL

package quicConnectionProofs where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib Spec
