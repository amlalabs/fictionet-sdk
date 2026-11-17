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
