import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas-xcrate/backends/lean"
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoHpack from "../../hpack/verification"
require protoHuffman from "../../huffman/verification"
require protoPrefixInt from "../../prefix-int/verification"
require protoHttp3 from "../../http3/verification"

package protoQpack where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoQpack
lean_lib QpackRules
@[default_target] lean_lib QpackTable
