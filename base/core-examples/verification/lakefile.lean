import Lake
open Lake DSL

require core from "../../core/verification"

-- The translated `base/core-examples/src` against core's theorems: an engine on a
-- pool.
package coreExamples
-- The Aeneas translation (`cargo xtask aeneas core-examples`).
-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib coreExamplesModules where
  roots := #[
    `PoolExample,
    `DiscardExample,
    `QuietStackExample]

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetCoreExamples where
  srcDir := "generated"
