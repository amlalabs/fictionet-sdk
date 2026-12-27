import DatagramsInterface.Effect.ErroredCoherence
import IpLayer.Lemmas.V4.Base.Taken

/-! # What IP hands up, read as the records of the rules (IPv6)

`ReadUp6`: a datagram for a transport, or an ICMPv6 error about one, says of its packet what the rules' record says. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerV6

open scoped Classical

/-- How an IPv6 `Datagram (Slice U8)` stands for `rfc/ip`'s `Received`. -/
def ReadDatagram6 (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (r : FictionetSpec.Ip.Host.Received) : Prop :=
  let w := wire d.packet.val
  r.source = source6 w ∧
  r.destination = destination6 w ∧
  r.specificDestination = specOf (destination6 w) d.specific ∧
  r.bytes = slice w d.start.val (d.end.val - d.start.val) ∧
  r.options = extensionHeaders6 w d.start.val ∧
  r.tos = UInt8.ofNat (trafficClass6 w) ∧
  r.replyAllowed = d.reply_allowed ∧
  r.directedBroadcast = d.directed_broadcast ∧
  r.link = (if d.link != .Unicast then .multicast else .unicast) ∧
  r.sourceDirectedBroadcast = d.source_directed_broadcast ∧
  r.fromOutside = d.from_outside ∧
  r.sourceAnycast = d.source_anycast ∧
  (∃ source destination, d.endpoints = .V6 source destination) ∧
  d.directed_broadcast = false ∧
  d.endpoints.delivery d.link d.directed_broadcast = ok d.delivery ∧
  RfcFormIpReading.ipDatagramWire d

/-- How an IPv6 `Errored (Slice U8)` stands for `rfc/ip`'s `Error`. -/
def ReadError6 (e : fictionet_interface_datagrams.Errored (Slice U8))
    (r : FictionetSpec.Ip.Host.Error) : Prop :=
  let w := wire e.packet.val
  let bytes := slice w e.start.val (e.end.val - e.start.val)
  40 ≤ e.start.val ∧
  e.start.val + 8 ≤ e.upper.val ∧
  e.upper.val ≤ e.end.val ∧
  e.end.val = e.packet.length ∧
  byteAt w 0 / 16 = 6 ∧
  r.control.ipv6 = true ∧
  r.control.source = source6 w ∧
  r.control.destination = destination6 w ∧
  r.control.hopLimit = e.hop_limit.val ∧
  r.control.fragmentHeader = e.fragment_header ∧
  r.control.header = slice w 0 e.start.val ∧
  r.control.specDest = specOf (destination6 w) e.specific ∧
  r.control.bytes = bytes ∧
  r.protocol = e.protocol.val ∧
  r.originalHeader = slice w (e.start.val + 8) (e.upper.val - (e.start.val + 8)) ∧
  r.quoted = slice w e.upper.val (e.end.val - e.upper.val) ∧
  r.message = .v6 (icmp6Message bytes) ∧
  RfcFormIpReading.ipCoherentError e ∧
  RfcFormIpReading.ipErroredWire e

/-- `ReadDatagram6 d r`, by name. -/
structure ReadDatagram6Fields (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (r : FictionetSpec.Ip.Host.Received) : Prop where
  source_eq : r.source = source6 (wire d.packet.val)
  destination_eq : r.destination = destination6 (wire d.packet.val)
  specific_eq : r.specificDestination = specOf (destination6 (wire d.packet.val)) d.specific
  bytes_eq : r.bytes = slice (wire d.packet.val) d.start.val (d.end.val - d.start.val)
  options_eq : r.options = extensionHeaders6 (wire d.packet.val) d.start.val
  tos_eq : r.tos = UInt8.ofNat (trafficClass6 (wire d.packet.val))
  reply_allowed_eq : r.replyAllowed = d.reply_allowed
  directed_broadcast_eq : r.directedBroadcast = d.directed_broadcast
  link_eq : r.link = (if d.link != .Unicast then .multicast else .unicast)
  source_directed_broadcast_eq : r.sourceDirectedBroadcast = d.source_directed_broadcast
  from_outside_eq : r.fromOutside = d.from_outside
  source_anycast_eq : r.sourceAnycast = d.source_anycast
  endpoints_v6 : ∃ source destination, d.endpoints = .V6 source destination
  no_directed_broadcast : d.directed_broadcast = false
  classified : d.endpoints.delivery d.link d.directed_broadcast = ok d.delivery
  wire : RfcFormIpReading.ipDatagramWire d

theorem ReadDatagram6.fields {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {r : FictionetSpec.Ip.Host.Received}
    (h : ReadDatagram6 d r) : ReadDatagram6Fields d r := by
  obtain ⟨x_source_eq, x_destination_eq, x_specific_eq, x_bytes_eq, x_options_eq, x_tos_eq,
      x_reply_allowed_eq, x_directed_broadcast_eq, x_link_eq, x_source_directed_broadcast_eq,
      x_from_outside_eq, x_source_anycast_eq, x_endpoints_v6, x_no_directed_broadcast, x_classified, x_wire⟩ := h
  exact { source_eq := x_source_eq,
          destination_eq := x_destination_eq,
          specific_eq := x_specific_eq,
          bytes_eq := x_bytes_eq,
          options_eq := x_options_eq,
          tos_eq := x_tos_eq,
          reply_allowed_eq := x_reply_allowed_eq,
          directed_broadcast_eq := x_directed_broadcast_eq,
          link_eq := x_link_eq,
          source_directed_broadcast_eq := x_source_directed_broadcast_eq,
          from_outside_eq := x_from_outside_eq,
          source_anycast_eq := x_source_anycast_eq
          endpoints_v6 := x_endpoints_v6
          no_directed_broadcast := x_no_directed_broadcast
          classified := x_classified
          wire := x_wire }

theorem ReadDatagram6Fields.spec {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {r : FictionetSpec.Ip.Host.Received}
    (h : ReadDatagram6Fields d r) : ReadDatagram6 d r :=
  ⟨h.source_eq, h.destination_eq, h.specific_eq, h.bytes_eq, h.options_eq, h.tos_eq,
      h.reply_allowed_eq, h.directed_broadcast_eq, h.link_eq, h.source_directed_broadcast_eq,
      h.from_outside_eq, h.source_anycast_eq, h.endpoints_v6, h.no_directed_broadcast, h.classified, h.wire⟩

/-- `ReadError6 e r`, by name. -/
structure ReadError6Fields (e : fictionet_interface_datagrams.Errored (Slice U8))
    (r : FictionetSpec.Ip.Host.Error) : Prop where
  start_ge_40 : 40 ≤ e.start.val
  upper_ge : e.start.val + 8 ≤ e.upper.val
  upper_le_end : e.upper.val ≤ e.end.val
  end_eq : e.end.val = e.packet.length
  version_6 : byteAt (wire e.packet.val) 0 / 16 = 6
  ipv6_eq : r.control.ipv6 = true
  source_eq : r.control.source = source6 (wire e.packet.val)
  destination_eq : r.control.destination = destination6 (wire e.packet.val)
  hop_limit_eq : r.control.hopLimit = e.hop_limit.val
  fragment_header_eq : r.control.fragmentHeader = e.fragment_header
  header_eq : r.control.header = slice (wire e.packet.val) 0 e.start.val
  spec_dest_eq : r.control.specDest = specOf (destination6 (wire e.packet.val)) e.specific
  bytes_eq : r.control.bytes = (slice (wire e.packet.val) e.start.val (e.end.val - e.start.val))
  protocol_eq : r.protocol = e.protocol.val
  original_header_eq : r.originalHeader = slice (wire e.packet.val) (e.start.val + 8) (e.upper.val - (e.start.val + 8))
  quoted_eq : r.quoted = slice (wire e.packet.val) e.upper.val (e.end.val - e.upper.val)
  message_eq : r.message = .v6 (icmp6Message (slice (wire e.packet.val) e.start.val (e.end.val - e.start.val)))
  coherent : RfcFormIpReading.ipCoherentError e
  wire : RfcFormIpReading.ipErroredWire e

theorem ReadError6.fields {e : fictionet_interface_datagrams.Errored (Slice U8)}
    {r : FictionetSpec.Ip.Host.Error}
    (h : ReadError6 e r) : ReadError6Fields e r := by
  obtain ⟨x_start_ge_40, x_upper_ge, x_upper_le_end, x_end_eq, x_version_6, x_ipv6_eq, x_source_eq,
      x_destination_eq, x_hop_limit_eq, x_fragment_header_eq, x_header_eq, x_spec_dest_eq,
      x_bytes_eq, x_protocol_eq, x_original_header_eq, x_quoted_eq, x_message_eq, x_coherent, x_wire⟩ := h
  exact { start_ge_40 := x_start_ge_40,
          upper_ge := x_upper_ge,
          upper_le_end := x_upper_le_end,
          end_eq := x_end_eq,
          version_6 := x_version_6,
          ipv6_eq := x_ipv6_eq,
          source_eq := x_source_eq,
          destination_eq := x_destination_eq,
          hop_limit_eq := x_hop_limit_eq,
          fragment_header_eq := x_fragment_header_eq,
          header_eq := x_header_eq,
          spec_dest_eq := x_spec_dest_eq,
          bytes_eq := x_bytes_eq,
          protocol_eq := x_protocol_eq,
          original_header_eq := x_original_header_eq,
          quoted_eq := x_quoted_eq,
          message_eq := x_message_eq
          coherent := x_coherent
          wire := x_wire }

theorem ReadError6Fields.spec {e : fictionet_interface_datagrams.Errored (Slice U8)}
    {r : FictionetSpec.Ip.Host.Error}
    (h : ReadError6Fields e r) : ReadError6 e r :=
  ⟨h.start_ge_40, h.upper_ge, h.upper_le_end, h.end_eq, h.version_6, h.ipv6_eq, h.source_eq,
      h.destination_eq, h.hop_limit_eq, h.fragment_header_eq, h.header_eq, h.spec_dest_eq,
      h.bytes_eq, h.protocol_eq, h.original_header_eq, h.quoted_eq, h.message_eq, h.coherent, h.wire⟩

/-- How an IPv6 `Up` record stands for `Whole.Up`. -/
def ReadUp6 :
    fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)) →
    Whole.Up → Prop
  | .Upward (.Transport pr d), .upward (.transport pr' r) =>
      pr.val = pr' ∧ ReadDatagram6 d r
  | .Upward (.Error pr e), .upward (.error pr' r) =>
      pr.val = pr' ∧ ReadError6 e r
  | _, _ => False

end IpLayerV6
