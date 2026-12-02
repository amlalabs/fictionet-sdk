import Lake
open Lake DSL

package protoPrefixIntSpec where
  leanOptions := #[⟨`warningAsError, false⟩]

-- Properties of the spec by itself: satisfiable, wire format, the QPACK floor.

@[default_target] lean_lib PrefixIntSpec where
  globs := #[.andSubmodules `PrefixInt.Spec]

@[default_target] lean_lib PrefixIntFacts where
  globs := #[.andSubmodules `PrefixInt.Facts]

@[default_target] lean_lib PrefixIntWitnesses where
  globs := #[.andSubmodules `PrefixInt.Witnesses]
