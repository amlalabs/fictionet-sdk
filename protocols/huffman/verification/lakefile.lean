import Lake
open Lake DSL

require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoHuffmanSpec from "../../../rfc/huffman"

package protoHuffman where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoHuffman
@[default_target] lean_lib HuffmanFacts
@[default_target] lean_lib HuffmanWork
@[default_target] lean_lib HuffmanRefines
