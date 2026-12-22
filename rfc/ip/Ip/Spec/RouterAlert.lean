import Ip.Spec.WireSpec

/-!
# The Router Alert option of IGMP and MLD messages
-/

namespace FictionetSpec.Ip

/- RFC text (verbatim):
RFC 2236 2:
  All IGMP messages described in this document are sent with IP
  TTL 1, and contain the IP Router Alert option [RFC 2113] in their IP
  header.

RFC 2113 2.1:
  Value:  A two octet code with the following values:
    0 - Router shall examine packet
    1-65535 - Reserved
-/
/-- The IPv4 datagram of an IGMP message contains the Router Alert option. -/
def Igmp2RouterAlert (d : Ipv4Datagram) : Prop :=
  .routerAlert 0#16 ∈ d.header.options

/- RFC text (verbatim):
RFC 3810 5:
  All MLDv2 messages
  described in this document MUST be sent with a link-local IPv6 Source
  Address, an IPv6 Hop Limit of 1, and an IPv6 Router Alert option
  [RFC2711] in a Hop-by-Hop Options header.

RFC 2711 2.1:
  Value:  A 2 octet code in network byte order with the following
  values:

     0        Datagram contains a Multicast Listener Discovery
              message [RFC-2710].
-/
/-- The IPv6 packet of an MLD message has a Hop-by-Hop Options header with the Router Alert option
of MLD. -/
def MldRouterAlert (p : Ipv6Packet) : Prop :=
  ∃ e ∈ p.exts, ∃ options, e.ext = .hopByHop options ∧ .routerAlert 0#16 ∈ options

end FictionetSpec.Ip
