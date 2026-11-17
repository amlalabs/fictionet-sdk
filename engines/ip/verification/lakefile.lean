import Lake
open Lake DSL

require protoIpSpec from "../../../protocols/ip/verification/spec"

package ipSpec where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib IpEngineSpec

@[default_target] lean_lib IpSatisfiable
