import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas-xcrate/backends/lean"
require protoPrefixIntSpec from "../../../prefix-int/verification/spec"

package protoHuffmanSpec where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"

@[default_target] lean_lib HuffmanProtoSpec
