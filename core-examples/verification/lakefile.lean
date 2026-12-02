import Lake
open Lake DSL

require coreProofs from "../../core/verification"

-- The translated `core-examples/src` against core's theorems: an engine on a
-- pool.
package coreExamplesProofs
-- The Aeneas translation (`cargo xtask aeneas core-examples`).
-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib coreExamplesProofsModules where
  roots := #[
    `FictionetCoreExamples,
    `PoolExample,
    `DiscardExample,
    `QuietStackExample]

