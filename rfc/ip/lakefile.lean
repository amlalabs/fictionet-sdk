import Lake
open Lake DSL

require rfcPrelude from "../prelude"
require rfcAddresses from "../addresses"

package rfcIp where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib IpSpec where
  globs := #[.andSubmodules `Ip.Spec]

@[default_target] lean_lib IpFacts where
  globs := #[.andSubmodules `Ip.Facts]

@[default_target] lean_lib IpWitnesses where
  globs := #[.andSubmodules `Ip.Witnesses]
