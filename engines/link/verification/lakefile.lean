import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require codecMeaning from "../../../codec/verification/meaning"
require protoLink from "../../../protocols/link/verification"
require linkSpec from "../../../protocols/link/verification/spec"
require addressesRoutesSpec from "../../../core/verification/address-spec"
require admissionSpec from "../../../core/verification/admission-spec"

package linkEngineSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib LinkEngineSpec

@[default_target] lean_lib Capacity

@[default_target] lean_lib LinkCollection

@[default_target] lean_lib LinkWork

@[default_target] lean_lib LinkAdapters

@[default_target] lean_lib LinkAdapterPreservation

@[default_target] lean_lib NdRefinement

@[default_target] lean_lib FictionetEngineLink

@[default_target] lean_lib LinkAddress

@[default_target] lean_lib LinkInitial

@[default_target] lean_lib LinkDerived

@[default_target] lean_lib LinkNeighbor

@[default_target] lean_lib LinkNeighborIsolation

@[default_target] lean_lib LinkNeighborConfirm

@[default_target] lean_lib LinkNeighborLearn

@[default_target] lean_lib LinkNeighborPackets

@[default_target] lean_lib TimerCapacity

@[default_target] lean_lib WorkCapacity

@[default_target] lean_lib QueueCapacity

@[default_target] lean_lib WireCapacity

@[default_target] lean_lib ReceiveCapacity

@[default_target] lean_lib HistoryCapacity

@[default_target] lean_lib LinkSatisfiable

-- The definitions the shared admission algebra replaced, kept as they were,
-- and their equivalence with the shared ones.
@[default_target] lean_lib LinkAdmissionEquivalence

-- Row removal as it was before it used the shared erasure, and its
-- equivalence with it. Nothing imports it.
@[default_target] lean_lib LinkRetirementEquivalence

-- The cooldowns, neighbor update, packet queue and history expiry as they
-- were before they used the shared Admission.Cooldown and Admission keyed
-- rows, and their equivalence with them. Nothing imports it.
@[default_target] lean_lib LinkTimerEquivalence

@[default_target] lean_lib LinkMachine

-- The ordered tables of the Rust engine.
@[default_target] lean_lib LinkRows
