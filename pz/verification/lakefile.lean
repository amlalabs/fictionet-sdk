import Lake
open Lake DSL

package pzProofs where
  leanOptions := #[⟨`warningAsError, false⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib pzProofsModules where
  roots := #[
    `FictionetPz,
    `PzAttr,
    `PzProofs,
    `PzBe,
    `PzBits,
    `PzVar]

