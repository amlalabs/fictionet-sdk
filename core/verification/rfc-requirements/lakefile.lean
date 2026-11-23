import Lake
open Lake DSL

-- The requirement map: every requirement of the RFCs the stack claims, taken
-- from the vendored texts in rfc/texts/, with the rfc/ rules that state it,
-- or "missing", or "not applicable" with the RFC's reason
-- (RfcRequirements.lean, RfcRequirements/Command.lean).
require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require rfcAcceptance from "../rfc-acceptance"
require protoTcpSpec from "../../../rfc/tcp"
require protoUdpSpec from "../../../rfc/udp"
require protoIpSpec from "../../../rfc/ip"
require linkSpec from "../../../rfc/link"
require protoDhcpSpec from "../../../rfc/dhcp"
require dnsSpec from "../../../rfc/dns"
require socketsSpec from "../../../rfc/sockets"
require domainNamesSpec from "../../../rfc/domain-names"

package rfcRequirements where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩, ⟨`autoImplicit, false⟩]

@[default_target] lean_lib RfcRequirements where
  globs := #[.andSubmodules `RfcRequirements]
