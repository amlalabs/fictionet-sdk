import Lake
open Lake DSL

require pzProofs from "../../verification"

package pzCheck where
  leanOptions := #[⟨`warningAsError, false⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib pzCheckModules where
  roots := #[
    `FictionetPzCheck,
    `FictionetPzCheckPz,
    `OptionRecord]

