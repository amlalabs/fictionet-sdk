import LinkEngineSpec
import IpProgress

/-! Ethernet demultiplexing and the IP send and failure paths. -/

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
its datagram. An IPv4 datagram in an RFC 1042 packet is received too (RFC
1122 section 2.3.3; `Link.Eth.snapClient`). Unsupported EtherTypes and
other LLC data remain outside this boundary. -/
def ethernetInput (frame : Link.Eth.Frame) : Option IpSpec.Interface.LinkInput :=
  match frame.payload with
  | .typed kind bytes =>
    if kind = Link.Eth.etherTypeIPv4 then
      some (.ipv4 bytes (ethernetCast frame.dst))
    else if kind = Link.Eth.etherTypeIPv6 then
      some (.ipv6 bytes (Link.Eth.isGroup frame.dst))
    else none
  | .llc data =>
    match Link.Eth.snapClient data with
    | some (kind, bytes) =>
      if kind = Link.Eth.etherTypeIPv4 then some (.ipv4 bytes (ethernetCast frame.dst)) else none
    | none => none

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
    (∃ bytes, frame.client = some (Link.Eth.etherTypeIPv4, bytes) ∧
      input = .ipv4 bytes (ethernetCast frame.dst)) ∨
    (∃ bytes, frame.payload = .typed Link.Eth.etherTypeIPv6 bytes ∧
      input = .ipv6 bytes (Link.Eth.isGroup frame.dst)) := by
  cases payload : frame.payload with
  | llc data =>
    simp only [ethernetInput, payload] at converted
    cases snap : Link.Eth.snapClient data with
    | none => simp [snap] at converted
    | some client =>
      obtain ⟨kind, bytes⟩ := client
      simp only [snap] at converted
      split at converted
      · rename_i kind4
        cases converted
        subst kind
        exact Or.inl ⟨bytes, by simp [Link.Eth.Frame.client, payload, snap], rfl⟩
      · cases converted
  | typed kind bytes =>
    simp only [ethernetInput, payload] at converted
    split at converted
    · rename_i kind4
      cases converted
      subst kind
      exact Or.inl ⟨bytes, by simp [Link.Eth.Frame.client, payload], rfl⟩
    · split at converted
      · rename_i kind6
        cases converted
        subst kind
        exact Or.inr ⟨bytes, rfl, rfl⟩
      · cases converted

/-- RFC 1122 2.3.3: an IPv4 datagram in an RFC 1042 packet reaches IP as
the same input an RFC 894 frame gives, with the frame's link class. -/
theorem ethernet_ipv4_snap (frame : Link.Eth.Frame) (bytes : Link.Bytes)
    (payload : frame.payload =
      .llc (Link.Eth.snapHeader Link.Eth.etherTypeIPv4 ++ bytes)) :
    ethernetInput frame = some (.ipv4 bytes (ethernetCast frame.dst)) := by
  simp [ethernetInput, payload, Link.Eth.snapClient_ipv4]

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

inductive Ingress where
  | link (action : LinkEngineSpec.Action)
  | ip (input : IpSpec.Interface.LinkInput)

/-- Decode ARP and ND using the link service, before passing an Ethernet
client packet to IP. One frame takes at most one of these paths. -/
def ingress {State : Type} (link : LinkEngineSpec.Interface.Engine State) (state : State)
    (wire : Link.Bytes) (frame : Link.Eth.Frame) : Option Ingress :=
  match link.receive state wire with
  | some action => some (.link action)
  | none => (ethernetInput frame).map Ingress.ip

theorem ingress_link {State : Type} (link : LinkEngineSpec.Interface.Engine State)
    (state : State) (wire : Link.Bytes) (frame : Link.Eth.Frame) (action : LinkEngineSpec.Action)
    (decoded : link.receive state wire = some action) :
    ingress link state wire frame = some (.link action) := by
  simp [ingress, decoded]

theorem ingress_ip_consumed {State : Type} {engine : IpSpec.Interface.Engine State}
    (obligations : IpSpec.Interface.Obligations engine) (cfg : IpSpec.Config)
    {before : State} (reachable : engine.Reachable cfg before) (input : IpSpec.Interface.LinkInput)
    (taken : engine.takes before input.message) :
    ∃ after, engine.input before input = some after ∧
      IpSpec.Interface.Guarantees cfg (engine.view before) input.message (engine.view after) ∧
      engine.Reachable cfg after := by
  obtain ⟨after, accepted⟩ := obligations.packet_input cfg reachable input taken
  exact ⟨after, accepted, (obligations.input cfg reachable input).1 after accepted⟩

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

/-- The selected hop and the final destination have separate roles:
neighbor resolution uses the hop and the on-wire payload stays intact. -/
def ipv6Send (frame : IpSpec.Frame) : LinkEngineSpec.Packet6 where
  source := Link.Nd.ip6At frame.bytes 8
  destination := Link.Nd.ip6At frame.bytes 24
  content := .data frame.bytes
  nextHop := some (Link.Nd.ip6At frame.nextHop 0)

theorem ipv6_send_preserves (frame : IpSpec.Frame) :
    (ipv6Send frame).source = Link.Nd.ip6At frame.bytes 8 ∧
    (ipv6Send frame).destination = Link.Nd.ip6At frame.bytes 24 ∧
    (ipv6Send frame).content = .data frame.bytes ∧
    (ipv6Send frame).nextHop = some (Link.Nd.ip6At frame.nextHop 0) :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem ip6At_toList (bytes : List UInt8) (width : bytes.length = 16) :
    (Link.Nd.ip6At bytes 0).toList = bytes := by
  apply List.ext_getElem
  · simpa using width.symm
  · intro i hi hb
    simp [Link.Nd.ip6At, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]

/-- Demultiplex an IP frame onto the sending actions of the link engine. -/
def linkSend (frame : IpSpec.Frame) : Option LinkEngineSpec.Action :=
  match IpSpec.Interface.etherType frame with
  | some 0x0800 => some (.send4 (ipv4Send frame))
  | some 0x86dd => some (.send6 (ipv6Send frame))
  | _ => none

theorem linkSend_ipv4 (frame : IpSpec.Frame)
    (family : IpSpec.Interface.etherType frame = some 0x0800) :
    linkSend frame = some (.send4 (ipv4Send frame)) := by
  simp [linkSend, family]

theorem linkSend_ipv6 (frame : IpSpec.Frame)
    (family : IpSpec.Interface.etherType frame = some 0x86dd) :
    linkSend frame = some (.send6 (ipv6Send frame)) := by
  simp [linkSend, family]

/-- A changed IP next hop is observable in the IPv4 action. -/
theorem ipv4_next_hop_distinct (left right : IpSpec.Frame)
    (different : left.nextHop ≠ right.nextHop) : ipv4Send left ≠ ipv4Send right := by
  intro same
  exact different (congrArg LinkEngineSpec.Packet4.destination same)

theorem ipv6_next_hop_distinct (left right : IpSpec.Frame)
    (leftWidth : left.nextHop.length = 16) (rightWidth : right.nextHop.length = 16)
    (different : left.nextHop ≠ right.nextHop) : ipv6Send left ≠ ipv6Send right := by
  intro same
  have hops := Option.some.inj (congrArg StackBoundary.Packet6.nextHop same)
  have sameList := congrArg (fun address : Link.Nd.Ip6 => address.toList) hops
  apply different
  simpa only [ip6At_toList _ leftWidth, ip6At_toList _ rightWidth] using sameList

/-- Publish the link owner's live IPv6 assignments before the next IP
call. A tentative or expired address is excluded by the link engine. -/
def takeLinkAddresses (cfg : IpSpec.Config) (link : LinkEngineSpec.State) : IpSpec.Config :=
  { cfg with
    own6 := fun address =>
      link.ipv6Enabled && address.length == 16 &&
        LinkEngineSpec.assigned link (Link.Nd.ip6At address 0) }

theorem link_address_withdrawn (cfg : IpSpec.Config) (link : LinkEngineSpec.State)
    (ip : IpSpec.Machine) (request : StackBoundary.IpSend)
    (withdrawn : LinkEngineSpec.assigned link (Link.Nd.ip6At request.source 0) = false)
    (ordinary : IpSpec.unspecified6 request.source = false) :
    ¬ IpSpec.Sendable6 (takeLinkAddresses cfg link) ip request := by
  intro sendable
  have own := sendable.2.2.2.1
  simp [takeLinkAddresses, withdrawn, ordinary] at own

open FictionetSpec.Ip in
/-- Resolution failure identifies the packet that was queued and the hop
used by its resolution attempt. IP checks it against the current route. -/
def failureInput : LinkEngineSpec.Output → Option IpSpec.Interface.LinkInput
  | .unresolved4 packet =>
      some (.failure ⟨false, packet.source, IpSpec.destination4 packet.bytes,
        v4Tos packet.bytes, packet.destination⟩)
  | .addressUnreachable packet _ =>
      packet.nextHop.map fun hop =>
        .failure ⟨true, packet.source.toList, packet.destination.toList, 0, hop.toList⟩
  | _ => none

theorem ipv4_failure_preserves (packet : LinkEngineSpec.Packet4) :
    failureInput (.unresolved4 packet) =
      some (.failure ⟨false, packet.source, IpSpec.destination4 packet.bytes,
        FictionetSpec.Ip.v4Tos packet.bytes, packet.destination⟩) := rfl

theorem ipv6_failure_preserves (packet : LinkEngineSpec.Packet6) (hop : Link.Nd.Ip6)
    (selected : packet.nextHop = some hop) (code : Nat) :
    failureInput (.addressUnreachable packet code) =
      some (.failure ⟨true, packet.source.toList, packet.destination.toList, 0, hop.toList⟩) := by
  simp [failureInput, selected]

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

/-- The link service owns the solicitation receive checks, including the
solicited-node prefix rule from RFC 4861 section 7.1.1. -/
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

end SolicitationExample

#print axioms ethernetCast_group
#print axioms ethernet_ipv4_link_classes
#print axioms ethernet_input_sound
#print axioms ethernet_input_refines
#print axioms ipv4_next_hop_distinct
#print axioms ipv6_next_hop_distinct
#print axioms ingress_ip_consumed
#print axioms link_address_withdrawn
#print axioms ipv4_failure_preserves
#print axioms ipv6_failure_preserves
#print axioms LinkEngineSpec.routePacket_uses_supplied_hop
#print axioms SolicitationExample.link_accepts

end LinkIpAgreement
