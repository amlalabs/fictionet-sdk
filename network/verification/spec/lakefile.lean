import Lake
open Lake DSL

package networkSpec

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib networkSpecModules where
  roots := #[
    `NetworkSpec,
    `NetworkRuns,
    `NetworkProgress,
    `NetworkRefinement,
    `NetworkMemory,
    `NetworkWork,
    `NetworkDelivery,
    `NetworkPath,
    `NetworkLoss]
