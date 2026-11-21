import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require dnsSpec from ".."
require protoUdpSpec from "../../udp"

package dnsOnUdp where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

/-- DNS on UDP: what `rfc/dns` takes from UDP against what `rfc/udp` gives. -/
@[default_target] lean_lib DnsOnUdp
