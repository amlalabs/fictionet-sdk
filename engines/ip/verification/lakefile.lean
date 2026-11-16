import Lake
open Lake DSL

require protoIpSpec from "../../../protocols/ip/verification/spec"

package ipSpec where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib IpEngineSpec
