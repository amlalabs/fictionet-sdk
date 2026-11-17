import Lake
open Lake DSL

require dhcpEngineSpec from "../verification"
require udpProofs from "../../udp/verification"
require ipSpec from "../../ip/verification"

package dhcpUdpAgreement where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib DhcpUdpAgreement
