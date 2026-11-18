import Lake
open Lake DSL

require protoQuicSpec from "../../../protocols/quic/verification/spec"
require protoTlsSpec from "../../../protocols/tls/verification/spec"
require sharedRttSpec from "../../../core/verification/rtt-spec"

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

-- The RTT state, initial RTT and PTO period as they were before they used
-- the shared RttSpec.Quic, their equivalence with it, and the bridges from the
-- shared estimator update and key-discard reset to the engine's own relations.
-- Nothing imports it.
@[default_target] lean_lib QuicConnRttEquivalence
