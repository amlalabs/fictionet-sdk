import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require protoDns from ".."
require dnsSpec from "../../../../rfc/dns"
require dnsEngineSpec from "../../../../engines/dns/verification"

package dnsWireProofs where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

-- The translated name emitter writes every name in line, so a name keeps its
-- meaning wherever it is written (RFC 1035 3.1, 4.1.4).
@[default_target] lean_lib DnsNameEmit

-- The translated receiver reads SRV by its spec layout (RFC 2782, RFC 3597 4).
@[default_target] lean_lib DnsSrvReceive

-- The translated TCP frame and EDNS option readers against the spec (RFC 1035
-- 4.2.2, RFC 7766 8, RFC 6891 6.1.2).
@[default_target] lean_lib DnsFraming
