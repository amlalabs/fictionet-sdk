import Lake
open Lake DSL

require rfcTimers from "../timers"
require rfcTcp from "../tcp"
package rfcDns
-- Mathlib, for the proofs below.

-- One lookup per reason the soft-error clause of LookupOk allows, and one with none.

-- A query to a server's configured port, accepted; to another port, rejected.

@[default_target] lean_lib DnsSpec where
  globs := #[.andSubmodules `Dns.Spec]

@[default_target] lean_lib DnsFacts where
  globs := #[.andSubmodules `Dns.Facts]

@[default_target] lean_lib DnsWitnesses where
  globs := #[.andSubmodules `Dns.Witnesses]

@[default_target] lean_lib DnsObserved where
  globs := #[.andSubmodules `Dns.Observed]
