import Lake
open Lake DSL

require simd from ".."

package simdSpec
-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib simdSpecModules where
  roots := #[
    `SimdSpec,
    `SimdExamples]
