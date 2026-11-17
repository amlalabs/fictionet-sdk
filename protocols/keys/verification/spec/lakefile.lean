import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas-xcrate/backends/lean"
require protoCharsetsSpec from "../../../charsets/verification/spec"

package protoKeysSpec where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"

@[default_target] lean_lib KeysProtoSpec

@[default_target] lean_lib KeysProtoVectors
