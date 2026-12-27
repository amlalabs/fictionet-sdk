

section

/-!
# Link interface views and invariants for Neighbor Discovery

The interface-level types and well-formedness invariants used by the Neighbor
Discovery wire relations (`LinkWireSpec`) and the link layer (`crates/layers/link`):

* `Eth.Mac` and `Eth.isGroup`: 48-bit MAC address and the I/G bit (IEEE 802.3
  clauses 3.2.3 and 3.3).
* `Nd.Ip6`, `Nd.isUnspecified`, `Nd.loopback`, `Nd.isLoopback`,
  `Nd.isMulticast`, `Nd.minLinkMtu`, `Nd.maxEthernetMtu`: IPv6 address helpers
  and link MTU bounds (RFC 4291 sections 2.5.2, 2.5.3, 2.7; RFC 8200
  section 5; RFC 2464 section 2).
* `Nd.Role`, `Nd.Receiver`, `Nd.Receiver.WellFormed`: receiving interface view
  and consistency invariant (RFC 4861 section 7.2.3; RFC 4291 sections 2.5.2,
  2.5.3, 2.7; RFC 4862 section 2).
* `Nd.AdvertisementState`, `Nd.Sender`, `Nd.Sender.WellFormed`: sending
  interface view and configuration invariant (RFC 4861 sections 6.2.1–6.2.5;
  RFC 4291 sections 2.5.2, 2.5.3, 2.6, 2.7; RFC 2464 sections 2, 6).

These constrain the host/interface environment, not the contents of an
incoming packet or outgoing wire codec; `crates/layers/link` proves its interface
meets them (`LinkLayerNdWire.sender_wellFormed`,
`LinkLayerReceive.view_receiver_calls`).
-/

namespace Link

namespace Eth

/-- A 48-bit MAC address, in the order its octets appear in the frame
(IEEE 802.3 clause 3.2.3 a)). -/
abbrev Mac := Vector UInt8 6

/-- The I/G bit: the first bit transmitted, which is the least significant
bit of the first octet (IEEE 802.3 clauses 3.2.3 b), d) and 3.3). Set means
a group address. -/
def isGroup (m : Mac) : Bool := m[0].toNat % 2 == 1

end Eth

namespace Nd

/-- An IPv6 address. -/
abbrev Ip6 := Vector UInt8 16

-- RFC 4291 sections 2.5.2 and 2.5.3, verbatim:
--
-- 2.5.2.  The Unspecified Address
--
--    The address 0:0:0:0:0:0:0:0 is called the unspecified address.  It
--    must never be assigned to any node.  It indicates the absence of an
--    address.  One example of its use is in the Source Address field of
--    any IPv6 packets sent by an initializing host before it has learned
--    its own address.
--
--    The unspecified address must not be used as the destination address
--    of IPv6 packets or in IPv6 Routing headers.  An IPv6 packet with a
--    source address of unspecified must never be forwarded by an IPv6
--    router.
--
-- 2.5.3.  The Loopback Address
--
--    The unicast address 0:0:0:0:0:0:0:1 is called the loopback address.
--    It may be used by a node to send an IPv6 packet to itself.  It must
--    not be assigned to any physical interface.  It is treated as having
--    Link-Local scope, and may be thought of as the Link-Local unicast
--    address of a virtual interface (typically called the "loopback
--    interface") to an imaginary link that goes nowhere.
--
--    The loopback address must not be used as the source address in IPv6
--    packets that are sent outside of a single node.  An IPv6 packet with
--    a destination address of loopback must never be sent outside of a
--    single node and must never be forwarded by an IPv6 router.  A packet
--    received on an interface with a destination address of loopback must
--    be dropped.

/-- The unspecified address :: (RFC 4291 section 2.5.2). -/
def isUnspecified (a : Ip6) : Bool := a.toList.all (· == 0)

/-- The loopback address ::1 (RFC 4291 section 2.5.3). -/
def loopback : Ip6 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- Whether `a` is the loopback address ::1 (RFC 4291 section 2.5.3). -/
def isLoopback (a : Ip6) : Bool := a == loopback

/-- Multicast: FF00::/8 (RFC 4291 section 2.7). -/
def isMulticast (a : Ip6) : Bool := a[0] == 0xFF

/-- The node's role (6.1.1 treats hosts and routers differently). -/
inductive Role where
  | host
  | router
deriving DecidableEq, Repr

/-- The receiving node's view needed by the checks: its role, for a
host its current first-hop router for each destination (8.1), the
interface's addresses that 7.2.3 names, and the interface's MTU limit (RFC
2464 section 2). -/
structure Receiver where
  role : Role
  firstHop : Ip6 → Option Ip6
  /-- The "valid" unicast and anycast addresses assigned to the receiving
  interface (7.2.3, [ADDRCONF] RFC 4862 section 2). -/
  valid : Ip6 → Bool
  /-- The unicast and anycast addresses for which the node is offering proxy
  service (7.2.3, 7.2.8). -/
  proxied : Ip6 → Bool
  /-- The "tentative" addresses of the receiving interface on which
  Duplicate Address Detection is being performed (7.2.3). A Neighbor
  Solicitation for one of them "should be processed as described in
  [ADDRCONF]", which `LinkNdHost` states (`Nd.Host.dadOnNs`). -/
  tentative : Ip6 → Bool
  /-- The manually configured MTU of the receiving Ethernet interface, if
  one is set (RFC 2464 section 2: an MTU option "larger than a manually
  configured value ... must be otherwise ignored"). -/
  configuredMtu : Option Nat

/-- Consistency of the receiver's actual interface view (RFC 4861 section
7.2.3; RFC 4291 sections 2.5.2, 2.5.3 and 2.7; RFC 4862 section 2). Unspecified,
loopback and multicast addresses cannot be valid, tentative or proxied unicast or
anycast addresses on a physical interface. A tentative address is not yet valid.
These constrain the environment, not the contents of an incoming packet. -/
def Receiver.WellFormed (rx : Receiver) : Prop :=
  (∀ a, rx.valid a || rx.proxied a || rx.tentative a →
    isUnspecified a = false ∧ isLoopback a = false ∧ isMulticast a = false)
  ∧ (∀ a, rx.tentative a → rx.valid a = false)

/-- The minimum link MTU of IPv6, 1280 octets (RFC 8200 section 5), and the
largest MTU of IPv6 on Ethernet, 1500 octets (RFC 2464 section 2). -/
def minLinkMtu : Nat := 1280
def maxEthernetMtu : Nat := 1500

/-- The interface's actual advertisement state (RFC 4861 sections 6.2.2
and 6.2.5). A former router may continue advertising after forwarding is
disabled, but only with Router Lifetime zero. This state comes from the
interface's configuration and its forwarding transition. -/
inductive AdvertisementState where
  | disabled
  | advertisingRouter
  | formerRouter
  /-- Final multicast advertisements when an interface ceases advertising
  (6.2.5), whether or not the node also ceases forwarding. -/
  | finalAdvertisements
deriving DecidableEq, Repr

/-- The sender's view needed by the sending rules. -/
structure Sender where
  role : Role
  /-- Addresses assigned to the sending interface. -/
  assigned : Ip6 → Prop
  /-- The sending interface's MAC address (RFC 2464 section 6: the address
  the interface currently responds to). -/
  mac : Eth.Mac
  /-- The link MTU (9: an ND packet including the IP header must not exceed
  it). At most 1500 on Ethernet (RFC 2464 section 2). -/
  linkMtu : Nat
  /-- MaxRtrAdvInterval in seconds (6.2.1), used by the Router Lifetime
  limit. `Encodes` requires the 6.2.1 range of 4 to 65535 (RFC 8319
  section 4) for any RA. -/
  maxRtrAdvInterval : Nat
  /-- MinRtrAdvInterval in seconds (6.2.1): "The minimum time allowed
  between sending unsolicited multicast Router Advertisements from the
  interface". `Encodes` requires its 6.2.1 range for any RA. -/
  minRtrAdvInterval : Nat
  /-- Addresses for which Duplicate Address Detection is in progress on the
  sending interface ([ADDRCONF], RFC 4862): the only case in which an NS may
  come from the unspecified address (4.3). -/
  dadInProgress : Ip6 → Prop
  /-- Addresses the node proxies for (7.2.8): addresses of other nodes for
  which it sends Neighbor Advertisements. -/
  proxied : Ip6 → Prop
  /-- Whether the interface is advertising, including the transition
  exceptions of 6.2.5. Advertisements are disabled by default (6.2.1). -/
  advertisements : AdvertisementState := .disabled

/-- An Ethernet IPv6 sender's configuration cannot evade the packet-size
or source-address rules: the MTU is between the IPv6 minimum and Ethernet
maximum (RFC 8200 section 5; RFC 2464 section 2), and assigned unicast or
anycast addresses exclude unspecified, loopback and multicast addresses
(RFC 4291 sections 2.5.2, 2.5.3, 2.6 and 2.7). The interface responds to
an individual MAC address (IEEE 802.3 clause 3.2.3; RFC 2464 section 6). -/
def Sender.WellFormed (s : Sender) : Prop :=
  minLinkMtu ≤ s.linkMtu ∧ s.linkMtu ≤ maxEthernetMtu
  ∧ Eth.isGroup s.mac = false
  ∧ (∀ a, s.assigned a ∨ s.proxied a ∨ s.dadInProgress a →
      isUnspecified a = false ∧ isLoopback a = false ∧ isMulticast a = false)
  ∧ (∀ a, s.dadInProgress a → ¬ s.assigned a)

/-- Profile clause for `Sender.WellFormed` (`rfc/link/DEVIATIONS.md`, Departs
from RFC 2464 section 2): allows the sender's `linkMtu` up to `maxMtu` octets
instead of capping at `maxEthernetMtu` (1500), while keeping the IPv6 minimum
link MTU (1280) and every address and MAC rule unchanged. At `maxMtu = 1500`
this is equivalent to canonical `Sender.WellFormed`. -/
def Sender.WellFormedUpTo (maxMtu : Nat) (s : Sender) : Prop :=
  minLinkMtu ≤ s.linkMtu ∧ s.linkMtu ≤ maxMtu
  ∧ Eth.isGroup s.mac = false
  ∧ (∀ a, s.assigned a ∨ s.proxied a ∨ s.dadInProgress a →
      isUnspecified a = false ∧ isLoopback a = false ∧ isMulticast a = false)
  ∧ (∀ a, s.dadInProgress a → ¬ s.assigned a)

end Nd

end Link

end
