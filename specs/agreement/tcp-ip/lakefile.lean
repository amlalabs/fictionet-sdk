import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require tcpSpec from "../../../engines/tcp/verification"
require ipSpec from "../../../engines/ip/verification"
require udpProofs from "../../../engines/udp/verification"
require udpIpAgreement from "../udp-ip"

-- The interface agreement between IP and the TCP host above it: the TCP/IP seam (UDP follows in this package)
-- Spec-done check 3 for that boundary.
package tcpIpAgreement where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib TcpIpAgreement
