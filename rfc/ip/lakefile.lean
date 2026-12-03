import Lake
open Lake DSL

require wirePrelude from "../../codec/verification/prelude"
require addressesRoutesSpec from "../../core/verification/address-spec"

package protoIpSpec where
  leanOptions := #[⟨`warningAsError, false⟩]

@[default_target] lean_lib IpSpec where
  globs := #[.andSubmodules `Ip.Spec]

@[default_target] lean_lib IpFacts where
  globs := #[.andSubmodules `Ip.Facts]

@[default_target] lean_lib IpWitnesses where
  globs := #[.andSubmodules `Ip.Witnesses]
