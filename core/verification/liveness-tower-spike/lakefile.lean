import Lake
open Lake DSL

-- The tower spike of the liveness design (unit S2). A step of a stack or a
-- fork is a run of each inner machine's own steps at one moment, and a fair
-- course of the tower serves every inner wake. The toy is a two-layer stack
-- whose lower side takes the network spec's packets.
require coreProofs from ".."
require networkSpec from "../../../network/verification/spec"

package livenessTowerSpike where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩, ⟨`autoImplicit, false⟩]

@[default_target] lean_lib TowerRuns
@[default_target] lean_lib TowerCourse
@[default_target] lean_lib TowerToy
