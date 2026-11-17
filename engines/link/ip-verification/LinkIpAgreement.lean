import LinkEngineSpec
import IpEngineSpec

/-! Conversions at the existing Ethernet, address-resolution and IP boundary.
These use the two layers' actual public types. They do not claim complete
interface agreement: IP has no input for link failure or address lifecycle
events, and its packet progress theorem still needs enabledness.
-/

namespace LinkIpAgreement

/-- The Ethernet destination class (RFC 1812 3.2): the broadcast address
(IEEE 802.3 3.2.3: all ones), another group address (individual/group bit
set), or an individual address. -/
def ethernetCast (dst : Link.Eth.Mac) : StackBoundary.LinkCast :=
  if dst = Link.Eth.broadcast then .broadcast
  else if Link.Eth.isGroup dst then .multicast
  else .unicast

/-- The class is unicast exactly when the address is individual, so IPv6's
group flag is the class's group-ness. -/
theorem ethernetCast_group (dst : Link.Eth.Mac) :
    (ethernetCast dst != .unicast) = Link.Eth.isGroup dst := by
  unfold ethernetCast
  split
  · rename_i all
    subst all
    decide
  · split <;> simp_all

/-- Preserve the decoded Ethernet client's complete bytes and actual link
classification: the destination class for IPv4 and the group indication
for IPv6. Type-frame padding remains with IP, whose length fields delimit
its datagram. Unsupported EtherTypes and LLC remain outside this boundary. -/
def ethernetInput (frame : Link.Eth.Frame) : Option IpSpec.Interface.LinkInput :=
  match frame.payload with
  | .typed kind bytes =>
    if kind = Link.Eth.etherTypeIPv4 then
      some (.ipv4 bytes (ethernetCast frame.dst))
    else if kind = Link.Eth.etherTypeIPv6 then
      some (.ipv6 bytes (Link.Eth.isGroup frame.dst))
    else none
  | .llc _ => none

theorem ethernet_ipv4 (frame : Link.Eth.Frame) (bytes : Link.Bytes)
    (payload : frame.payload = .typed Link.Eth.etherTypeIPv4 bytes) :
    ethernetInput frame = some (.ipv4 bytes (ethernetCast frame.dst)) := by
  simp [ethernetInput, payload]

theorem ethernet_ipv6 (frame : Link.Eth.Frame) (bytes : Link.Bytes)
    (payload : frame.payload = .typed Link.Eth.etherTypeIPv6 bytes) :
    ethernetInput frame = some (.ipv6 bytes (Link.Eth.isGroup frame.dst)) := by
  simp [ethernetInput, payload, Link.Eth.etherTypeIPv4, Link.Eth.etherTypeIPv6]

/-- All successful conversions preserve exactly the payload and link
classification; the conversion does not infer it from the IP destination. -/
theorem ethernet_input_sound (frame : Link.Eth.Frame) (input : IpSpec.Interface.LinkInput)
    (converted : ethernetInput frame = some input) :
    (∃ bytes, frame.payload = .typed Link.Eth.etherTypeIPv4 bytes ∧
      input = .ipv4 bytes (ethernetCast frame.dst)) ∨
    (∃ bytes, frame.payload = .typed Link.Eth.etherTypeIPv6 bytes ∧
      input = .ipv6 bytes (Link.Eth.isGroup frame.dst)) := by
  cases payload : frame.payload with
  | llc bytes => simp [ethernetInput, payload] at converted
  | typed kind bytes =>
    simp only [ethernetInput, payload] at converted
    split at converted
    · rename_i kind4
      cases converted
      subst kind
      exact Or.inl ⟨bytes, rfl, rfl⟩
    · split at converted
      · rename_i kind6
        cases converted
        subst kind
        exact Or.inr ⟨bytes, rfl, rfl⟩
      · cases converted

/-- RFC 1812 3.2 and 4.3.2.7: the same IPv4 octets in a frame to an
individual address, to a multicast address and to the broadcast address
reach IP as three different inputs, unicast, multicast and broadcast. -/
theorem ethernet_ipv4_link_classes (bytes : Link.Bytes) (src : Link.Eth.Mac) :
    ethernetInput ⟨Link.Examples.xMac, src, none, .typed Link.Eth.etherTypeIPv4 bytes⟩ =
      some (.ipv4 bytes .unicast) ∧
    ethernetInput ⟨#v[0x01, 0x00, 0x5E, 0, 0, 1], src, none,
      .typed Link.Eth.etherTypeIPv4 bytes⟩ = some (.ipv4 bytes .multicast) ∧
    ethernetInput ⟨Link.Eth.broadcast, src, none, .typed Link.Eth.etherTypeIPv4 bytes⟩ =
      some (.ipv4 bytes .broadcast) := by
  have u : ethernetCast Link.Examples.xMac = .unicast := by decide
  have m : ethernetCast #v[0x01, 0x00, 0x5E, 0, 0, 1] = .multicast := by decide
  have b : ethernetCast Link.Eth.broadcast = .broadcast := by decide
  exact ⟨by rw [ethernet_ipv4 _ bytes rfl, u], by rw [ethernet_ipv4 _ bytes rfl, m],
    by rw [ethernet_ipv4 _ bytes rfl, b]⟩

/-- A successful IP call on an Ethernet client's value has the real IP
transition guarantee, with no extra check in the conversion. -/
theorem ethernet_input_refines {σ : Type} {engine : IpSpec.Interface.Engine σ}
    (obligations : IpSpec.Interface.Obligations engine) (config : IpSpec.Config)
    {before after : σ} (reachable : engine.Reachable config before)
    (frame : Link.Eth.Frame) (input : IpSpec.Interface.LinkInput)
    (converted : ethernetInput frame = some input)
    (taken : engine.input before input = some after) :
    IpSpec.Interface.Guarantees config (engine.view before) input.message
      (engine.view after) ∧ engine.Reachable config after := by
  have _ := ethernet_input_sound frame input converted
  exact (obligations.input config reachable input).1 after taken

/-- RFC 826 fields have the same meaning at both boundaries. The IP
compatibility record carries explicit lengths; the link packet derives them
from its address fields. -/
def arpToIp (packet : LinkEngineSpec.ArpPacket) : IpSpec.Arp where
  hardware := packet.hrd
  protocol := packet.pro
  hardwareLength := packet.sha.length
  protocolLength := packet.spa.length
  operation := packet.op
  senderMac := packet.sha
  senderIp := packet.spa
  targetMac := packet.tha
  targetIp := packet.tpa

def arpToLink (packet : IpSpec.Arp) : LinkEngineSpec.ArpPacket where
  hrd := packet.hardware
  pro := packet.protocol
  op := packet.operation
  sha := packet.senderMac
  spa := packet.senderIp
  tha := packet.targetMac
  tpa := packet.targetIp

theorem arp_roundtrip (packet : LinkEngineSpec.ArpPacket) :
    arpToLink (arpToIp packet) = packet := by
  cases packet
  rfl

theorem arp_valid_roundtrip (packet : IpSpec.Arp) (valid : IpSpec.ValidArp packet) :
    arpToIp (arpToLink packet) = packet := by
  rcases packet with ⟨h, p, hl, pl, op, sm, si, tm, ti⟩
  rcases valid with ⟨_, _, hhl, hpl, _, hsm, _, hsi, _⟩
  change hl = 6 at hhl
  change pl = 4 at hpl
  change sm.length = 6 at hsm
  change si.length = 4 at hsi
  simp only [arpToIp, arpToLink]
  congr <;> omega

/-- The lower IPv4 send uses IP's chosen next hop as the ARP lookup key.
The remote IP destination remains in the unmodified packet bytes. -/
def ipv4Send (frame : IpSpec.Frame) : LinkEngineSpec.Packet4 where
  source := IpSpec.source4 frame.bytes
  destination := frame.nextHop
  bytes := frame.bytes

theorem ipv4_send_preserves (frame : IpSpec.Frame) :
    (ipv4Send frame).source = IpSpec.source4 frame.bytes ∧
    (ipv4Send frame).destination = frame.nextHop ∧
    (ipv4Send frame).bytes = frame.bytes := ⟨rfl, rfl, rfl⟩

/-- IPv6 data representation conversion. Unlike IPv4, Link's current send6
action has no field for IP's chosen next hop: its routePacket recomputes it.
Consequently this conversion alone does not prove routing agreement. -/
def ipv6Send (frame : IpSpec.Frame) : LinkEngineSpec.Packet6 where
  source := Link.Nd.ip6At frame.bytes 8
  destination := Link.Nd.ip6At frame.bytes 24
  content := .data frame.bytes

theorem ipv6_send_preserves (frame : IpSpec.Frame) :
    (ipv6Send frame).source = Link.Nd.ip6At frame.bytes 8 ∧
    (ipv6Send frame).destination = Link.Nd.ip6At frame.bytes 24 ∧
    (ipv6Send frame).content = .data frame.bytes := ⟨rfl, rfl, rfl⟩

/-- A changed IP next hop is observable in the IPv4 action. -/
theorem ipv4_next_hop_distinct (left right : IpSpec.Frame)
    (different : left.nextHop ≠ right.nextHop) : ipv4Send left ≠ ipv4Send right := by
  intro same
  exact different (congrArg LinkEngineSpec.Packet4.destination same)

/-- The same change cannot be represented by the present IPv6 action.
This is a precise missing field, not an assumed route agreement. -/
theorem ipv6_next_hop_lost (frame : IpSpec.Frame) (hop : List UInt8) :
    ipv6Send { frame with nextHop := hop } = ipv6Send frame := rfl

/-- The existing public lower input carries only received packets or ARP.
It cannot represent any higher-layer delivery advice, much less the unsent
packet and failure code carried by link resolution failures. -/
theorem lower_input_not_advice (input : IpSpec.Interface.LinkInput)
    (ipv6 positive : Bool) (source remote : List UInt8) (tos : Nat) :
    input.message ≠ .advise ipv6 positive source remote tos := by
  cases input <;> simp [IpSpec.Interface.LinkInput.message]

namespace SolicitationExample

def target : Link.Nd.Ip6 := #v[254, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def destination : Link.Nd.Ip6 := #v[255, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 255, 0, 0, 2]

def ip : Link.Nd.IpFields := ⟨Vector.replicate 16 0, destination, 255, [], 0, none⟩

def raw : Link.Bytes := [135, 0, 0, 0, 0, 0, 0, 0] ++ target.toList

def bytes : Link.Bytes :=
  [135, 0] ++ Link.u16 (Link.Nd.checksumFor ip raw) ++ raw.drop 4

def receiver : Link.Nd.Receiver where
  role := .host
  firstHop := fun _ => none
  valid := fun a => a == target
  proxied := fun _ => false
  tentative := fun _ => false
  configuredMtu := none

def control : IpSpec.Control where
  ipv6 := true
  source := ip.src.toList
  destination := destination.toList
  hopLimit := 255
  fragmentHeader := false
  header := []
  specDest := none
  bytes := bytes

/-- RFC 4861 section 7.1.1 checks the solicited-node prefix on reception,
not equality to this target's particular multicast group. This otherwise
valid, checksummed solicitation exposes the disagreement in IP's duplicate
ND validator. -/
theorem link_accepts : Link.Nd.Valid receiver ip bytes ⟨.ns target, []⟩ := by
  refine ⟨?_, .neighborSolicitation, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro a h
      simp only [receiver, Bool.or_false, beq_iff_eq] at h
      subst a
      decide
    · intro a h
      cases h
  · decide
  · decide +kernel
  · intro h
    cases h
  · decide +kernel

theorem ip_rejects : ¬ IpSpec.ValidNeighbor control := by
  intro valid
  have ns := valid.2.2.2.2.2.2.2.2.2.2.2.2.1
  have required := (ns (by decide)).2 (by decide)
  have wrong : control.destination ≠
      [255, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 255] ++
        ((control.bytes.drop 8).take 16).drop 13 := by decide +kernel
  exact wrong required

end SolicitationExample

#print axioms ethernetCast_group
#print axioms ethernet_ipv4_link_classes
#print axioms ethernet_input_sound
#print axioms ethernet_input_refines
#print axioms arp_valid_roundtrip
#print axioms ipv4_next_hop_distinct
#print axioms ipv6_next_hop_lost
#print axioms SolicitationExample.link_accepts
#print axioms SolicitationExample.ip_rejects

end LinkIpAgreement
