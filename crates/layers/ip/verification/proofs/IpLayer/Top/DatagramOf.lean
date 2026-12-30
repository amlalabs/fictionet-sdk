import RfcFormIpHost

/-! # The datagram that a fragment belongs to -/

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerQueue

/-- The datagram that the fragment `f` belongs to, as its receiver names it (RFC 791 section 3.2, RFC 8200 section 4.5). -/
def datagramOf (f : StackBoundary.Frame) : Key :=
  if (frameKey f).ipv6 then Host.key6 f.bytes 40 else Host.key4 f.bytes

end IpLayerQueue
