import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../core/verification"

-- The translated `core-examples/src` against core's theorems: an engine on a
-- pool.
package coreExamplesProofs where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

-- The Aeneas translation (`cargo xtask aeneas core-examples`).
@[default_target] lean_lib FictionetCoreExamples

@[default_target] lean_lib PoolExample

@[default_target] lean_lib DiscardExample

@[default_target] lean_lib QuietStackExample
