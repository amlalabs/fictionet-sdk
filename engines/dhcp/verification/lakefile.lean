import Lake
open Lake DSL

require protoDhcpSpec from "../../../protocols/dhcp/verification/spec"

package dhcpEngineSpec where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"

@[default_target] lean_lib DhcpEngineSpec
