import Lake
open Lake DSL

-- The Aeneas translation (`cargo xtask aeneas layer-tcp`).
require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require layerBoundary from "../../boundary/verification"
require protoTcp from "../../../protocols/tcp/verification"
require protoTcpSpec from "../../../rfc/tcp"

package layerTcp where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetLayerTcp

-- RFC 9293 Table 6: the acceptability test against rfc/tcp.
@[default_target] lean_lib TcpLayerAcceptable

-- RFC 9293 section 3.10.7.4, RFC 7323 section 5.3, RFC 5961: an arriving
-- segment in the synchronized states and SYN-RECEIVED against rfc/tcp.
@[default_target] lean_lib TcpLayerArrive
