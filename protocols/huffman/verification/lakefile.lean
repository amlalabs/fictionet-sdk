import Lake
open Lake DSL

require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoHuffmanSpec from "../../../rfc/huffman"

package protoHuffman where
  leanOptions := #[⟨`warningAsError, false⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoHuffmanModules where
  roots := #[
    `FictionetProtoHuffman,
    `HuffmanFacts,
    `HuffmanWork,
    `HuffmanRefines]
