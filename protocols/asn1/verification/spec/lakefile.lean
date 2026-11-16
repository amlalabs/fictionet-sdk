import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas-xcrate/backends/lean"
require protoCharsetsSpec from "../../../charsets/verification/spec"

package asn1Spec where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib Asn1ProtoSpec
