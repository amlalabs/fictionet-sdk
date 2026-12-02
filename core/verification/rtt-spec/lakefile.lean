import Lake
open Lake DSL

package sharedRttSpec where
  leanOptions := #[⟨`warningAsError, false⟩]

@[default_target] lean_lib RttSpec
