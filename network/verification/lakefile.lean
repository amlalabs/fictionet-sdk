import Lake
open Lake DSL

-- The network's proofs: the translated network refines the network spec.
require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../core/verification"
require networkSpec from "spec"

package networkProofs where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

-- The Aeneas translation (`cargo xtask aeneas network`).
@[default_target] lean_lib FictionetNetwork

@[default_target] lean_lib NetBasic

@[default_target] lean_lib NetHeader

@[default_target] lean_lib NetSorted

@[default_target] lean_lib NetLookup

@[default_target] lean_lib NetRouteFacts

@[default_target] lean_lib NetLookupBuild

@[default_target] lean_lib NetTimeFacts

@[default_target] lean_lib NetTimeline

@[default_target] lean_lib NetTimelineBuild

@[default_target] lean_lib NetSetup

@[default_target] lean_lib NetHeap

@[default_target] lean_lib NetRanked

@[default_target] lean_lib NetCreate

@[default_target] lean_lib NetRankedOps

@[default_target] lean_lib NetModel

@[default_target] lean_lib NetReach

@[default_target] lean_lib NetBasics

@[default_target] lean_lib NetView

@[default_target] lean_lib NetDeliver

@[default_target] lean_lib NetWake

@[default_target] lean_lib NetFate

@[default_target] lean_lib NetTake

@[default_target] lean_lib NetAdvanceModel

@[default_target] lean_lib NetRelease

@[default_target] lean_lib NetMid

@[default_target] lean_lib NetSettle

@[default_target] lean_lib NetAdvance

@[default_target] lean_lib NetRefines
