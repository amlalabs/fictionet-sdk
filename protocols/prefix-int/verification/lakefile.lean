import Lake
open Lake DSL

require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoPrefixIntSpec from "../../../rfc/prefix-int"

package protoPrefixInt where
  leanOptions := #[⟨`warningAsError, false⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoPrefixIntModules where
  roots := #[
    `FictionetProtoPrefixInt,
    `SpecFacts,
    `Refines]
@[default_target] lean_lib PrefixIntWork where
  roots := #[`Refines.Work]
