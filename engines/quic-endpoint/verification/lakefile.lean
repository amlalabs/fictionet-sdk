import Lake
open Lake DSL

require protoQuicSpec from "../../../protocols/quic/verification/spec"
require cryptoSpec from "../../../core/verification/crypto-spec"

package quicEndpointSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib QuicEndpointEngineSpec

@[default_target] lean_lib QuicEndpointMemory

@[default_target] lean_lib QuicEndpointProgress

@[default_target] lean_lib QuicEndpointProtocol

-- Spec done check 5: queue growth per step.
@[default_target] lean_lib QuicEndpointWork

-- RFC 9000 5.1, 10.3.2: connection IDs issued once per endpoint lifetime.
@[default_target] lean_lib QuicEndpointIssue

@[default_target] lean_lib QuicEndpointIssueWitness
