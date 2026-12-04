import Lake
open Lake DSL

require rfcCharsets from "../charsets"

package rfcAsn1 where
  leanOptions := #[⟨`warningAsError, true⟩]

-- Properties of the spec by itself: satisfiable, wire format.

@[default_target] lean_lib Asn1Spec where
  globs := #[.andSubmodules `Asn1.Spec]

@[default_target] lean_lib Asn1Facts where
  globs := #[.andSubmodules `Asn1.Facts]

@[default_target] lean_lib Asn1Witnesses where
  globs := #[.andSubmodules `Asn1.Witnesses]
