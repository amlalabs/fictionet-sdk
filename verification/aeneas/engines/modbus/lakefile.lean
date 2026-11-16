import Lake
open Lake DSL

package modbusSpec where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib Spec
