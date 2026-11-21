import Lake
open Lake DSL

-- The RFC acceptance test (`RfcAcceptance.lean`). It reads only Lean, so any
-- package can require it; see core/verification/README.md.
package rfcAcceptance where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib RfcAcceptance
