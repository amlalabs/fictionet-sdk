import Lake
open Lake DSL

require udpProofs from "../../../engines/udp/verification"
require ipSpec from "../../../engines/ip/verification"

-- The interface agreement between IP and UDP above it: the UDP face of the
-- IP/transport seam. Spec-done check 3 for that boundary.
package udpIpAgreement where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib UdpIpAgreement
