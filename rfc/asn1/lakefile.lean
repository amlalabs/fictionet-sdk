import Lake
open Lake DSL

require protoCharsetsSpec from "../charsets"

package asn1Spec where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib Asn1ProtoSpec
@[default_target] lean_lib Asn1Work
@[default_target] lean_lib Asn1Ber
-- Properties of the spec by itself: satisfiable, wire format.
@[default_target] lean_lib Asn1Properties
