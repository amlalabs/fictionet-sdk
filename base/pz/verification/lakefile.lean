import Lake
open Lake DSL

package pz where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib pzModules where
  roots := #[
    `PzAttr,
    `PzProofs,
    `PzBe,
    `PzBits,
    `PzVar]

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetPz where
  srcDir := "generated"
