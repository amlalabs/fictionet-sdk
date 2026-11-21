import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require dnsSpec from ".."
require domainNamesSpec from "../../../rfc/domain-names"

package dnsNames where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

/-- The names of `rfc/dns` against the shared names of `rfc/domain-names`. -/
@[default_target] lean_lib DnsNames
