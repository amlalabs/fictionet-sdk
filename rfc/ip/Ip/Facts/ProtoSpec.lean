import Ip.Facts.WireSpec
import Ip.Spec.ProtoSpec

section

namespace FictionetSpec.Ip
/-- With the mode off, the receive rule is the default rule. -/
theorem ipv6UdpReceiveChecksum_default (p : Ipv6Packet) :
    Ipv6UdpReceiveChecksum .off p ↔ Ipv6UdpDefaultChecksum p := by
  simp [Ipv6UdpReceiveChecksum, Ipv6UdpZeroChecksum.off]

/-- With the mode off, the send rule is the default rule. -/
theorem ipv6UdpSendChecksum_default (p : Ipv6Packet) :
    Ipv6UdpSendChecksum .off p ↔ Ipv6UdpDefaultSendChecksum p := by
  simp [Ipv6UdpSendChecksum, Ipv6UdpZeroChecksum.off]

namespace RfcExamples
set_option maxRecDepth 4096
/-- RFC 1812 4.3.2.7: a router sends no ICMP error about a packet that
arrived as a link-layer multicast, whatever the cause. -/
theorem router_link_multicast_unanswered (ctx : Icmp4ErrorContext) (a : Ipv4Arrival)
    (router : ctx.isRouter = true) (multicast : a.linkLayerMulticast = true)
    (cause : Icmp4Cause) (out : Ipv4Datagram) (x : Icmp4Message) :
    ¬ Icmp4ErrorResponse ctx a cause out x :=
  fun h => h.2.2.1 (Or.inr ⟨router, multicast⟩)

end RfcExamples
end FictionetSpec.Ip

end
