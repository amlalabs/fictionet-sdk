import Lake
open Lake DSL

require dnsSpec from "../../../protocols/dns/verification/spec"

package dnsEngineSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib DnsEngineSpec

@[default_target] lean_lib DnsCapacity

@[default_target] lean_lib DnsSatisfiable
