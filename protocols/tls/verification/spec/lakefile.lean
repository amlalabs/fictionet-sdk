import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas-xcrate/backends/lean"
require protoCharsetsSpec from "../../../charsets/verification/spec"
require protoX509Spec from "../../../x509/verification/spec"
require protoKeysSpec from "../../../keys/verification/spec"

package protoTlsSpec where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"

@[default_target] lean_lib TlsProtoSpec
