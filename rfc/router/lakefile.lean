import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require protoIpSpec from "../ip"

package routerRfcSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩, ⟨`autoImplicit, false⟩]

/-- The rules RFC 1812, RFC 8200 and RFC 4443 set for a router that receives
one packet on one interface and forwards it, delivers it to itself or
discards it, with the ICMP it originates. -/
@[default_target] lean_lib RouterSpec

/-- The rules met all at once: a concrete router, worked examples from the
RFC text, and rejection checks. -/
@[default_target] lean_lib RouterSatisfiable

/-- A router that takes a packet and does nothing with it breaks the rules
where they require an answer. -/
@[default_target] lean_lib RouterDoNothing

/-- Round-3 audit positive and negative witnesses for R3-C7 and R3-M1. -/
@[default_target] lean_lib RouterAuditR3Witnesses
