import Lake
open Lake DSL

-- The requirement map: every requirement of the RFCs the stack claims, taken
-- from the vendored texts in rfc/texts/, with the rfc/ rules that state it,
-- or "missing", or "not applicable" with the RFC's reason
-- (RfcRequirements.lean, RfcRequirements/Command.lean).
require toolsAcceptance from "../acceptance"
require rfcTcp from "../../../rfc/tcp"
require rfcUdp from "../../../rfc/udp"
require rfcIp from "../../../rfc/ip"
require rfcLink from "../../../rfc/link"
require rfcDhcp from "../../../rfc/dhcp"
require rfcDns from "../../../rfc/dns"
require rfcSockets from "../../../rfc/sockets"
require rfcDomainNames from "../../../rfc/domain-names"

package toolsRequirements where
  leanOptions := #[⟨`warningAsError, true⟩, ⟨`autoImplicit, false⟩]

@[default_target] lean_lib RfcRequirements where
  globs := #[.andSubmodules `RfcRequirements]
