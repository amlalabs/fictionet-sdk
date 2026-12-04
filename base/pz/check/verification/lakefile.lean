import Lake
open Lake DSL

require pz from "../../verification"

package pzCheck where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib pzCheckModules where
  roots := #[
    `FictionetPzCheckPz,
    `OptionRecord]

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetPzCheck where
  srcDir := "generated"
