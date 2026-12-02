import Lake
open Lake DSL

-- The network's proofs: the translated network refines the network spec.
require coreProofs from "../../core/verification"
require codecProofs from "../../codec/verification"
require networkSpec from "spec"

package networkProofs
-- The Aeneas translation (`cargo xtask aeneas network`).
-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib networkProofsModules where
  roots := #[
    `FictionetNetwork,
    `NetBasic,
    `NetHeader,
    `NetLookup,
    `NetRouteFacts,
    `NetLookupBuild,
    `NetSetup,
    `NetHeap,
    `NetRanked,
    `NetCreate,
    `NetRankedOps,
    `NetModel,
    `NetReach,
    `NetBasics,
    `NetView,
    `NetDeliver,
    `NetWake,
    `NetFate,
    `NetTake,
    `NetRefines]

