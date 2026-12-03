import Lake
open Lake DSL

package serialArithmeticSpec where
  leanOptions := #[⟨`warningAsError, false⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib serialArithmeticSpecModules where
  roots := #[
    `SerialArithmetic,
    `Satisfiable,
    `SerialWork]

