import Lake
open Lake DSL

package protoHttpsigSpec where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib StructuredFields where
  globs := #[.andSubmodules `StructuredFields]
@[default_target] lean_lib SignatureBase where
  globs := #[.andSubmodules `SignatureBase]
