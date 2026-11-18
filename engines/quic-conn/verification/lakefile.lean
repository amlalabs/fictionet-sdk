import Lake
open Lake DSL

require protoQuicSpec from "../../../protocols/quic/verification/spec"
require protoTlsSpec from "../../../protocols/tls/verification/spec"

package quicConnectionProofs where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib QuicConnEngineSpec
@[default_target] lean_lib QuicPathEngineSpec
@[default_target] lean_lib QuicPacketEngineSpec
@[default_target] lean_lib QuicConnProgress
@[default_target] lean_lib QuicConnMemory
@[default_target] lean_lib QuicConnProtocol

-- The packet-number decoder as it was before it used the shared
-- SerialArithmetic.Quic.appendixCandidate, its equivalence with it, and the
-- bridge to the shared checked decoder. Nothing imports it.
@[default_target] lean_lib QuicConnSerialEquivalence

-- Spec done check 1: the whole-connection memory bound.
@[default_target] lean_lib QuicConnBound

-- Spec done check 5: the work bound.
@[default_target] lean_lib QuicConnWork

-- The bound admits ordinary traffic.
@[default_target] lean_lib QuicConnBoundExample
