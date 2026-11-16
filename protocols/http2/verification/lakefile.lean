import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas-xcrate/backends/lean"
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoHpack from "../../hpack/verification"
require protoHttp1 from "../../http1/verification"
require protoHuffman from "../../huffman/verification"
require protoPrefixInt from "../../prefix-int/verification"

package protoHttp2 where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoHttp2
@[default_target] lean_lib HttpProofs
