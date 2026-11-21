import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../core/verification"

-- The translated `core-examples/src` against core's theorems: a stack of three
-- layers, and an engine on a pool.
package coreExamplesProofs where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

-- The Aeneas translation (`cargo xtask aeneas core-examples`).
@[default_target] lean_lib FictionetCoreExamples

@[default_target] lean_lib ExampleSpec

@[default_target] lean_lib Example

@[default_target] lean_lib LivenessExample

@[default_target] lean_lib LinesExample

@[default_target] lean_lib AnswersWorked

@[default_target] lean_lib PoolExample
