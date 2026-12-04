import Lake
open Lake DSL

package rfcSerial where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib rfcSerialModules where
  roots := #[
    `SerialArithmetic,
    `Satisfiable,
    `SerialWork]

