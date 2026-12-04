import Lake
open Lake DSL

-- The RFC acceptance test (`RfcAcceptance.lean`). It reads only Lean, so any
-- package can require it; see base/core/verification/README.md.
package toolsAcceptance where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The tags the shape report reads (`RfcTags.lean`): a spec can import them
-- without importing the checker.
-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib toolsAcceptanceModules where
  roots := #[
    `RfcTags,
    `RfcAcceptance]

