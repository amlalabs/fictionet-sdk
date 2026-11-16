import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas-xcrate/backends/lean"
require coreProofs from "../core"
require codecProofs from "../codec"
require protoHpack from "../proto-hpack"
require protoHuffman from "../proto-huffman"
require protoPrefixInt from "../proto-prefix-int"
require protoHttp3 from "../proto-http3"

package protoQpack where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoQpack
lean_lib QpackRules
@[default_target] lean_lib QpackTable
