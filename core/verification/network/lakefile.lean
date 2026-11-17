import Lake
open Lake DSL

-- The network's proofs: the translated network refines the network spec.
require coreProofs from ".."
require networkSpec from "../network-spec"

package networkProofs where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"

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

@[default_target] lean_lib NetContainment

@[default_target] lean_lib NetRanked

@[default_target] lean_lib NetImpl

@[default_target] lean_lib NetRankedOps
