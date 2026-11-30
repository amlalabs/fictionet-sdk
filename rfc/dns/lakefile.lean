import Lake
open Lake DSL

require timersSpec from "../../core/verification/timers-spec"
require protoTcpSpec from "../tcp"
require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))

package dnsSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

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
