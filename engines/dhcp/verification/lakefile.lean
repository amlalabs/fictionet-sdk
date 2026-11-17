import Lake
open Lake DSL

require protoDhcpSpec from "../../../protocols/dhcp/verification/spec"
require protoDhcp from "../../../protocols/dhcp/verification"

package dhcpEngineSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib DhcpEngineSpec where
  roots := #[`DhcpEngineSpec, `DhcpEngineSpec.Capacity, `DhcpEngineSpec.Probes,
    `DhcpEngineSpec.ClientCapacity, `DhcpEngineSpec.Packing,
    `DhcpEngineSpec.ClientOutputCapacity, `DhcpEngineSpec.ClientOutputBound,
    `DhcpEngineSpec.RememberedLease, `DhcpEngineSpec.OfferCapacity,
    `DhcpEngineSpec.BindingCapacity, `DhcpEngineSpec.BindingHistory]
