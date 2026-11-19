import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require protoHuffmanSpec from "../../../huffman/verification/spec"
require admissionSpec from "../../../../core/verification/admission-spec"

package protoHpackSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib HpackProtoSpec
@[default_target] lean_lib HpackWork
-- The integer definitions the prefix-int spec replaced, kept as they were,
-- and their equivalence with the shared ones.
@[default_target] lean_lib HpackIntEquivalence
-- The table size the core admission spec's charge replaced, kept as it was,
-- and its equivalence with the shared one.
@[default_target] lean_lib HpackTableEquivalence

-- The decoding context, block processing and the decoder relation
-- (RFC 7541 sections 2 to 4 and 6), moved here from the HTTP/2 engine spec.
@[default_target] lean_lib HpackDecodeSpec

-- A decoder function, proved to decide `Decodes` (strict).
@[default_target] lean_lib HpackReference
