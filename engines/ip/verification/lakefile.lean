import Lake
open Lake DSL

require protoIpSpec from "../../../protocols/ip/verification/spec"
require addressesRoutesSpec from "../../../core/verification/address-spec"

package ipSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib IpEngineSpec

@[default_target] lean_lib IpAdapterPreservation

@[default_target] lean_lib IpSatisfiable

@[default_target] lean_lib IpRateLimit

@[default_target] lean_lib IpReassembly4

@[default_target] lean_lib IpReassembly6

@[default_target] lean_lib IpIcmpResponder

@[default_target] lean_lib IpProgress

@[default_target] lean_lib IpSpecDone
