import Lake
open Lake DSL

package sharedRttSpec where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib RttSpec
