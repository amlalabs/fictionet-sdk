import Lake
open Lake DSL

require core from "../../../base/core/verification"
require codec from "../../../base/codec/verification"
require rfcPrefixInt from "../../../rfc/prefix-int"

package protoPrefixInt where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoPrefixIntModules where
  roots := #[
    `SpecFacts,
    `Refines]
@[default_target] lean_lib PrefixIntWork where
  roots := #[`Refines.Work]

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetProtoPrefixInt where
  srcDir := "generated"
