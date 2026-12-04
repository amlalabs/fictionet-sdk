import Lake
open Lake DSL

-- The consequences of check D of the stack acceptance test
-- (crm/ideas/stack-acceptance-proposal-fable-20261123.md, section 5): D1 to
-- D12 stated over what crosses the stack's two outer sides, each a Prop over
-- the predicate the headline theorem will conclude, and each shown not to
-- follow from the safety half alone (the stack that gives nothing).
require core from "../../../base/core/verification"
require rfcLink from "../../../rfc/link"
require rfcUdp from "../../../rfc/udp"
require rfcIp from "../../../rfc/ip"
require rfcTcp from "../../../rfc/tcp"

package stackConsequences where
  leanOptions := #[⟨`warningAsError, true⟩, ⟨`autoImplicit, false⟩]

@[default_target] lean_lib StackConsequences
