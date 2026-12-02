import Lake
open Lake DSL

require protoHuffmanSpec from "../huffman"

package protoQpackSpec
-- The decoder state: the dynamic table, the encoder and decoder states,
-- section decoding with blocked streams, and the stream rules (RFC 9204
-- sections 2 to 5).

-- Properties of the spec by itself: satisfiability, the wire format, progress
-- and liveness, and agreement with the specs below it.

@[default_target] lean_lib QpackSpec where
  globs := #[.andSubmodules `Qpack.Spec]

@[default_target] lean_lib QpackFacts where
  globs := #[.andSubmodules `Qpack.Facts]

@[default_target] lean_lib QpackWitnesses where
  globs := #[.andSubmodules `Qpack.Witnesses]
