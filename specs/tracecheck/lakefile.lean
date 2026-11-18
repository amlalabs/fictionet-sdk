import Lake
open Lake DSL

require dnsSpec from "../../protocols/dns/verification/spec"
require http2Spec from "../../engines/http2/verification"

package tracecheck where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib DnsTrace where
  globs := #[.submodules `DnsTrace]

@[default_target] lean_lib H2Trace where
  globs := #[.submodules `H2Trace]
