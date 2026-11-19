import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require protoPrefixIntSpec from "../../../prefix-int/verification/spec"

package protoHuffmanSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib HuffmanProtoSpec
@[default_target] lean_lib HuffmanIntWork
-- The integer definitions the prefix-int spec replaced, kept as they were,
-- and their equivalence with the shared ones.
@[default_target] lean_lib HuffmanIntEquivalence
