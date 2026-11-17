import Lake
open Lake DSL

package serialArithmeticSpec where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib SerialArithmetic

@[default_target] lean_lib Satisfiable
@[default_target] lean_lib SerialWork
