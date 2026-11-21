import Lake
open Lake DSL

package protoPrefixIntSpec where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib PrefixIntProtoSpec
-- Properties of the spec by itself: satisfiable, wire format, the QPACK floor.
@[default_target] lean_lib PrefixIntProperties
