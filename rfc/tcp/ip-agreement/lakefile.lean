import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require protoTcpSpec from ".."
require protoIpSpec from "../../ip"

-- TCP on IP: what rfc/tcp says it receives from below is what rfc/ip says it
-- hands up. A package of its own so that the packages requiring rfc/tcp do
-- not take on rfc/ip.
package tcpIpRfcAgreement where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib TcpIpRfcAgreement
