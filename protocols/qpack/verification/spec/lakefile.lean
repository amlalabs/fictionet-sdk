import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require protoHuffmanSpec from "../../../huffman/verification/spec"
require admissionSpec from "../../../../core/verification/admission-spec"

package protoQpackSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib QpackProtoSpec
@[default_target] lean_lib QpackWork
-- The Huffman and integer definitions the shared specs replaced, kept as
-- they were, and their equivalence with the shared ones.
@[default_target] lean_lib QpackCodecEquivalence

-- The decoder state: the dynamic table, the encoder and decoder states,
-- section decoding with blocked streams, and the stream rules (RFC 9204
-- sections 2 to 5), moved here from the HTTP/3 engine spec.
@[default_target] lean_lib QpackDecodeSpec
