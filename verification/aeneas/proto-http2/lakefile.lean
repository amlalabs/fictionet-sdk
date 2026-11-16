import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas-xcrate/backends/lean"
require coreProofs from "../core"
require codecProofs from "../codec"
require protoHpack from "../proto-hpack"
require protoHttp1 from "../proto-http1"
require protoHuffman from "../proto-huffman"
require protoPrefixInt from "../proto-prefix-int"

package protoHttp2 where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoHttp2
@[default_target] lean_lib HttpProofs
