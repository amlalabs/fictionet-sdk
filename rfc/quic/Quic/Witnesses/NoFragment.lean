import Quic.Witnesses.Fixtures
import StackBoundary

section

namespace QuicSpec
/-- Ordinary QUIC sends use path-dependent DF. -/
example : sendDfMode none = .Want := rfl

/-- A request that leaves fragmentation to IP fails the rule, over either
family. -/
example (ipv6 floorHeld : Bool) : ¬ IpSendOk (requestNoFragmentEx ipv6 .Dont) floorHeld := by
  simp [IpSendOk, requestNoFragmentEx]

/-- On an unlocked IPv4 path, the default request sets DF. -/
example : IpSendOk (requestNoFragmentEx false (sendDfMode none)) false := by
  simp [IpSendOk, requestNoFragmentEx, sendDfMode]

/-- On a locked IPv4 path, path-dependent DF can allow fragmentation. -/
example : ¬ IpSendOk (requestNoFragmentEx false .Want) true := by
  simp [IpSendOk, requestNoFragmentEx]

/-- An explicit DF request meets the policy even at the floor. -/
example (ipv6 floorHeld : Bool) : IpSendOk (requestNoFragmentEx ipv6 (sendDfMode (some .Do))) floorHeld := by
  trivial

end QuicSpec

end
