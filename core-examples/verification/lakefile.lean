import Lake
open Lake DSL

require coreProofs from "../../core/verification"

-- The translated `core-examples/src` against core's theorems: an engine on a
-- pool.
package coreExamplesProofs
-- The Aeneas translation (`cargo xtask aeneas core-examples`).
@[default_target] lean_lib FictionetCoreExamples

@[default_target] lean_lib PoolExample

@[default_target] lean_lib DiscardExample

@[default_target] lean_lib QuietStackExample
