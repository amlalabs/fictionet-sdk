import IpLayer.Lemmas.V4.Base.Taken

/-! # Named views of `ReadDatagram4` and `ReadError4`

`ReadDatagram4` and `ReadError4` keep their conjunctions (the RFC form reads
them in that shape); IP's proofs build and read them through these views, one
named field per conjunct, in the definition's order and with its text (the
definition's `let`s written out). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerV4

/-- The facts of `ReadDatagram4 d r`, by name. -/
structure ReadDatagram4Fields (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (r : FictionetSpec.Ip.Host.Received) : Prop where
  source_eq : r.source = source4 (wire d.packet.val)
  destination_eq : r.destination = destination4 (wire d.packet.val)
  specific_eq : r.specificDestination = specOf (destination4 (wire d.packet.val)) d.specific
  bytes_eq : r.bytes = slice (wire d.packet.val) d.start.val (d.end.val - d.start.val)
  options_eq : r.options = passedOptions4 (wire d.packet.val)
  tos_eq : r.tos = UInt8.ofNat (v4Tos (wire d.packet.val))
  reply_allowed_eq : r.replyAllowed = d.reply_allowed
  directed_broadcast_eq : r.directedBroadcast = d.directed_broadcast
  link_eq : r.link = castOf d.link
  source_directed_broadcast_eq : r.sourceDirectedBroadcast = d.source_directed_broadcast
  from_outside_eq : r.fromOutside = d.from_outside
  source_anycast_eq : r.sourceAnycast = d.source_anycast
  endpoints : ∃ source destination, d.endpoints = .V4 source destination
  classified : d.specific ≠ .Acquiring → d.endpoints.delivery d.link d.directed_broadcast = ok d.delivery
  wire : RfcFormIpReading.ipDatagramWire d

/-- `ReadDatagram4`, read by name. -/
theorem ReadDatagram4.fields {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {r : FictionetSpec.Ip.Host.Received} (hview : ReadDatagram4 d r) : ReadDatagram4Fields d r := by
  obtain ⟨x_source_eq, x_destination_eq, x_specific_eq, x_bytes_eq, x_options_eq, x_tos_eq,
      x_reply_allowed_eq, x_directed_broadcast_eq, x_link_eq, x_source_directed_broadcast_eq,
      x_from_outside_eq, x_source_anycast_eq, x_endpoints, x_classified, x_wire⟩ := hview
  exact ⟨x_source_eq, x_destination_eq, x_specific_eq, x_bytes_eq, x_options_eq, x_tos_eq,
      x_reply_allowed_eq, x_directed_broadcast_eq, x_link_eq, x_source_directed_broadcast_eq,
      x_from_outside_eq, x_source_anycast_eq, x_endpoints, x_classified, x_wire⟩

/-- `ReadDatagram4`, from its named facts. -/
theorem ReadDatagram4Fields.spec {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {r : FictionetSpec.Ip.Host.Received} (hview : ReadDatagram4Fields d r) : ReadDatagram4 d r := by
  obtain ⟨x_source_eq, x_destination_eq, x_specific_eq, x_bytes_eq, x_options_eq, x_tos_eq,
      x_reply_allowed_eq, x_directed_broadcast_eq, x_link_eq, x_source_directed_broadcast_eq,
      x_from_outside_eq, x_source_anycast_eq, x_endpoints, x_classified, x_wire⟩ := hview
  exact ⟨x_source_eq, x_destination_eq, x_specific_eq, x_bytes_eq, x_options_eq, x_tos_eq,
      x_reply_allowed_eq, x_directed_broadcast_eq, x_link_eq, x_source_directed_broadcast_eq,
      x_from_outside_eq, x_source_anycast_eq, x_endpoints, x_classified, x_wire⟩

/-- The facts of `ReadError4 e r`, by name. -/
structure ReadError4Fields (e : fictionet_interface_datagrams.Errored (Slice U8))
    (r : FictionetSpec.Ip.Host.Error) : Prop where
  start_ge_20 : 20 ≤ e.start.val
  upper_ge : e.start.val + 8 ≤ e.upper.val
  upper_le_end : e.upper.val ≤ e.end.val
  end_eq_length : e.end.val = e.packet.length
  version_4 : byteAt (wire e.packet.val) 0 / 16 = 4
  not_ipv6 : r.control.ipv6 = false
  source_eq : r.control.source = source4 (wire e.packet.val)
  destination_eq : r.control.destination = destination4 (wire e.packet.val)
  hop_limit_eq : r.control.hopLimit = e.hop_limit.val
  fragment_header_eq : r.control.fragmentHeader = e.fragment_header
  header_eq : r.control.header = slice (wire e.packet.val) 0 e.start.val
  spec_dest_eq : r.control.specDest = specOf (destination4 (wire e.packet.val)) e.specific
  bytes_eq : r.control.bytes = slice (wire e.packet.val) e.start.val (e.end.val - e.start.val)
  protocol_eq : r.protocol = e.protocol.val
  original_header_eq : r.originalHeader =
    slice (wire e.packet.val) (e.start.val + 8) (e.upper.val - (e.start.val + 8))
  quoted_eq : r.quoted = slice (wire e.packet.val) e.upper.val (e.end.val - e.upper.val)
  message_eq : r.message =
    .v4 (icmp4Message (slice (wire e.packet.val) e.start.val (e.end.val - e.start.val)))
  coherent : RfcFormIpReading.ipCoherentError e
  wire : RfcFormIpReading.ipErroredWire e

/-- `ReadError4`, from its named facts. -/
theorem ReadError4Fields.spec {e : fictionet_interface_datagrams.Errored (Slice U8)}
    {r : FictionetSpec.Ip.Host.Error} (hview : ReadError4Fields e r) : ReadError4 e r := by
  obtain ⟨x_start_ge_20, x_upper_ge, x_upper_le_end, x_end_eq_length, x_version_4, x_not_ipv6,
      x_source_eq, x_destination_eq, x_hop_limit_eq, x_fragment_header_eq, x_header_eq,
      x_spec_dest_eq, x_bytes_eq, x_protocol_eq, x_original_header_eq, x_quoted_eq,
      x_message_eq, x_coherent, x_wire⟩ := hview
  exact ⟨x_start_ge_20, x_upper_ge, x_upper_le_end, x_end_eq_length, x_version_4, x_not_ipv6,
      x_source_eq, x_destination_eq, x_hop_limit_eq, x_fragment_header_eq, x_header_eq,
      x_spec_dest_eq, x_bytes_eq, x_protocol_eq, x_original_header_eq, x_quoted_eq,
      x_message_eq, x_coherent, x_wire⟩

/-- `ReadError4`, read by name. -/
theorem ReadError4.fields {e : fictionet_interface_datagrams.Errored (Slice U8)}
    {r : FictionetSpec.Ip.Host.Error} (hview : ReadError4 e r) : ReadError4Fields e r := by
  obtain ⟨x_start_ge_20, x_upper_ge, x_upper_le_end, x_end_eq_length, x_version_4, x_not_ipv6,
      x_source_eq, x_destination_eq, x_hop_limit_eq, x_fragment_header_eq, x_header_eq,
      x_spec_dest_eq, x_bytes_eq, x_protocol_eq, x_original_header_eq, x_quoted_eq,
      x_message_eq, x_coherent, x_wire⟩ := hview
  exact ⟨x_start_ge_20, x_upper_ge, x_upper_le_end, x_end_eq_length, x_version_4, x_not_ipv6,
      x_source_eq, x_destination_eq, x_hop_limit_eq, x_fragment_header_eq, x_header_eq,
      x_spec_dest_eq, x_bytes_eq, x_protocol_eq, x_original_header_eq, x_quoted_eq,
      x_message_eq, x_coherent, x_wire⟩

end IpLayerV4
