import Lake
open Lake DSL

require dnsSpec from ".."
require domainNamesSpec from "../../../rfc/domain-names"

package dnsNames
/-- The names of `rfc/dns` against the shared names of `rfc/domain-names`. -/
@[default_target] lean_lib DnsNames
