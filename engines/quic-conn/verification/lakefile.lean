import Lake
open Lake DSL

require protoQuicSpec from "../../../protocols/quic/verification/spec"
require protoTlsSpec from "../../../protocols/tls/verification/spec"

package quicConnectionProofs where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib QuicConnEngineSpec
@[default_target] lean_lib QuicPathEngineSpec
@[default_target] lean_lib QuicPacketEngineSpec
