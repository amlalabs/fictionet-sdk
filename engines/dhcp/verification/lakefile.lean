import Lake
open Lake DSL

require protoDhcpSpec from "../../../protocols/dhcp/verification/spec"
require protoDhcp from "../../../protocols/dhcp/verification"

package dhcpEngineSpec where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"

@[default_target] lean_lib DhcpEngineSpec where
  roots := #[`DhcpEngineSpec, `DhcpEngineSpec.Capacity, `DhcpEngineSpec.Probes,
    `DhcpEngineSpec.ClientCapacity, `DhcpEngineSpec.Packing,
    `DhcpEngineSpec.ClientOutputCapacity, `DhcpEngineSpec.ClientOutputBound,
    `DhcpEngineSpec.RememberedLease]
