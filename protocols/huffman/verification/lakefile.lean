import Lake
open Lake DSL

require core from "../../../base/core/verification"
require codec from "../../../base/codec/verification"
require rfcHuffman from "../../../rfc/huffman"

package protoHuffman where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoHuffmanModules where
  roots := #[
    `HuffmanFacts,
    `HuffmanWork,
    `HuffmanRefines]

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetProtoHuffman where
  srcDir := "generated"
