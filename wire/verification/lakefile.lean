import Lake
open Lake DSL

-- The network's proofs: the translated network refines the network spec.
require core from "../../base/core/verification"
require codec from "../../base/codec/verification"
require wireSpec from "spec"

package wire
-- The Aeneas translation (`cargo xtask aeneas network`).
-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib wireModules where
  roots := #[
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

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetNetwork where
  srcDir := "generated"
