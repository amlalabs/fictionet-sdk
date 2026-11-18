import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require protoHuffmanSpec from "../../../huffman/verification/spec"

package protoQpackSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib QpackProtoSpec
@[default_target] lean_lib QpackWork
-- The Huffman and integer definitions the shared specs replaced, kept as
-- they were, and their equivalence with the shared ones.
@[default_target] lean_lib QpackCodecEquivalence
