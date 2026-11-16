import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas-xcrate/backends/lean"
require coreProofs from "../core"
require codecProofs from "../codec"
require protoHuffman from "../proto-huffman"
require protoPrefixInt from "../proto-prefix-int"

package protoHpack where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoHpack
