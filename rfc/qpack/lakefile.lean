import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require protoHuffmanSpec from "../huffman"

package protoQpackSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib QpackProtoSpec

-- The decoder state: the dynamic table, the encoder and decoder states,
-- section decoding with blocked streams, and the stream rules (RFC 9204
-- sections 2 to 5).
@[default_target] lean_lib QpackDecodeSpec

-- Properties of the spec by itself: satisfiability, the wire format, progress
-- and liveness, and agreement with the specs below it.
@[default_target] lean_lib QpackProperties
