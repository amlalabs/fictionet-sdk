import Lake
open Lake DSL

require dnsEngineSpec from ".."
require udpProofs from "../../../udp/verification"
require tcpSpec from "../../../tcp/verification"

package dnsLayers where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib DnsLayers
