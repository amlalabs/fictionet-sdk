import Quic.Witnesses.Fixtures
import StackBoundary

section

namespace QuicSpec
/-- A request that leaves fragmentation to IP fails the rule, over either
family. -/
example (ipv6 : Bool) : ¬ IpSendOk (requestNoFragmentEx ipv6 false) := by
  simp [IpSendOk, requestNoFragmentEx]

/-- A request that sets Don't Fragment meets it. -/
example (ipv6 : Bool) : IpSendOk (requestNoFragmentEx ipv6 true) := rfl

end QuicSpec

end
