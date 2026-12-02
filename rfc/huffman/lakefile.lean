import Lake
open Lake DSL

require protoPrefixIntSpec from "../prefix-int"

package protoHuffmanSpec where
  leanOptions := #[⟨`warningAsError, false⟩]

-- The integer definitions the prefix-int spec replaced, kept as they were,
-- and their equivalence with the shared ones.
-- Properties of the spec by itself: satisfiable, wire format, agreement with prefix-int.

@[default_target] lean_lib HuffmanSpec where
  globs := #[.andSubmodules `Huffman.Spec]

@[default_target] lean_lib HuffmanFacts where
  globs := #[.andSubmodules `Huffman.Facts]

@[default_target] lean_lib HuffmanWitnesses where
  globs := #[.andSubmodules `Huffman.Witnesses]
