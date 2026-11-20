import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require tcpIpAgreement from "../tcp-ip"

-- The UDP face of the IP/transport seam, over the seam's state: the handle
-- rule and the sends. It reads the seam spec (specs/agreement/tcp-ip), which
-- reads the face's functions (specs/agreement/udp-ip), so it is its own package.
package udpIpSeam where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib UdpIpSeam
