import Lake
open Lake DSL

require protoIp from ".."
require protoIpSpec from "../../../../rfc/ip"
require codecMeaning from "../../../../codec/verification/meaning"

package ipWireProofs where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib IpWire

@[default_target] lean_lib Ipv4Run
