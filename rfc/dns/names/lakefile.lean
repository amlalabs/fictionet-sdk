import Lake
open Lake DSL

require rfcDns from ".."
require rfcDomainNames from "../../domain-names"

package rfcDnsNames
/-- The names of `rfc/dns` against the shared names of `rfc/domain-names`. -/
@[default_target] lean_lib DnsNames
