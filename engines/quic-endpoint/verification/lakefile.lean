import Lake
open Lake DSL

require protoQuicSpec from "../../../protocols/quic/verification/spec"
require cryptoSpec from "../../../core/verification/crypto-spec"

package quicEndpointSpec where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib QuicEndpointEngineSpec
