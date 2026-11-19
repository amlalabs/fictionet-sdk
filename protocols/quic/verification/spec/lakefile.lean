import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require wirePrelude from "../../../../codec/verification/prelude"
require serialArithmeticSpec from "../../../../core/verification/serial-spec"

package protoQuicSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib QuicProtoSpec
-- The varint definitions the shared WireVarint replaced, kept as they were,
-- and their equivalence with the shared ones.
@[default_target] lean_lib QuicVarintEquivalence
-- Packet-number reconstruction as it was before it used the shared
-- SerialArithmetic.Quic.appendixCandidate, and its equivalence with it.
@[default_target] lean_lib QuicPnEquivalence
