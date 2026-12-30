import IpLayer.Lemmas.SpecFields.Recv4
import IpLayer.Lemmas.SpecFields.StepArrive
import IpLayer.Lemmas.V4.Base.Datagram
import FictionetLayerIp.Groups.v4_deliver

/-! # An IPv4 datagram for a transport

`deliver_transport4`: `v4.deliver` of a datagram that carries no ICMP hands it up, and leaves the host. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
  {g4 : List U32} {g6 : List U128} {link : fictionet_interface_packets.LinkCast} {cast : v4.Cast4}
  {p : Slice U8} {h : fictionet_proto_ip.ipv4.Header}

/-- **`v4.deliver` of an IPv4 datagram for a transport.** -/
theorem deliver_transport4 (q : Whole.State) (taken : v4.taken_ingress p = ok (some h)) (other : h.protocol ≠ 1#u8)
    (whole : Whole4 (wire p.val)) (named : cast ≠ .Not) (known : cast ≠ .Acquiring)
    (valid : ∃ mtu, ConfigOk { c with mtu } e4 e6 g4 g6)
    (table : cast ≠ .Ours → ∃ s4, mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4 ∧
      host.v4_len.val ≤ s4.length ∧ s4.val.take host.v4_len.val = e4)
    (addressed : Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link))
    (ours : cast = .Ours ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) ∧
      IsLocal4 e4 h.destination ∧ link ≠ .Broadcast)
    (broadcast : cast = .Broadcast ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) ∧
      IsBcast4 e4 h.destination ∧ ¬ IsLocal4 e4 h.destination) :
    ∃ dg record, v4.deliver mem host now h { cast, link } p = ok (.Up (.Upward (.Transport h.protocol dg)), host) ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv4 (wire p.val) (castOf link)
        (.transport (v4Protocol (wire p.val)) record)) q ∧
      ReadUp4 (.Upward (.Transport h.protocol dg)) (.upward (.transport (v4Protocol (wire p.val)) record)) ∧
      0 < dg.packet.length ∧ byteAt (wire dg.packet.val) 0 / 16 = 4 ∧
      dg.link = link ∧ wire dg.packet.val = datagram4 (wire p.val) := by
  have info := taken_ingress_spec p
  rw [taken, WP.spec_ok] at info
  obtain ⟨info, allowed⟩ := info
  have shape := info.well_formed.fields
  have protocol : v4Protocol (wire p.val) ≠ 1 := fun e => other (UScalar.eq_of_val_eq (by rw [info.protocol_eq, e]; rfl))
  have total := info.total_len_eq
  have fits : h.total_len.val ≤ p.length := by rw [total]; exact shape.total_le_len.trans (wire_length _).le
  obtain ⟨packet, cut, value, length⟩ := ok_of_spec (show
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p { «end» := h.total_len } ⦃ sl =>
        sl.val = p.val.slice 0 h.total_len.val ∧ sl.length = h.total_len.val ⦄ by
    step as ⟨sl, is, long⟩; exact ⟨is, long⟩)
  have packetWire : wire packet.val = datagram4 (wire p.val) := by
    rw [value, total]; unfold datagram4; simp [List.slice, wire_take]
  obtain ⟨mtu, valid⟩ := valid
  obtain ⟨dg, built⟩ := datagram_spec mem { c with mtu } e4 e6 g4 g6 valid host h cast table link packet (wire p.val)
      info.well_formed
    whole protocol packetWire info.header_len_eq total info.source_eq info.destination_eq info.tos_eq named known addressed
    ours broadcast
  obtain ⟨spec, interfaces, dest, addresses, read⟩ := built.received
  refine ⟨dg, received4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) spec interfaces, ?_,
      ⟨.inl ⟨allowed, .inl (Recv4TransportFields.spec {
      accepted := ⟨info.well_formed, whole, addressed, info.clean⟩, protocol_eq := rfl, protocol_ne_icmp := protocol
      upper := by simp [hostOf, RfcFormIpReading.ipHostOf, protocol]
      dest_spec := spec, interfaces := interfaces, spec_dest := dest
      interface_addresses := addresses, received := rfl }), (absurd ·.1 protocol),
      (absurd whole ·.2.2.2)⟩, rfl⟩, ⟨info.protocol_eq, read⟩, ?_, ?_,
      built.link_eq, built.packet_eq ▸ packetWire⟩
  · unfold v4.deliver
    simp only [v4.ICMP, other, ↓reduceIte, cut, bind_ok, built.run]
  · have := shape.ihl_ge_5; have := shape.header_le_total
    rw [built.packet_eq, length, total]; omega
  · have := shape.ihl_ge_5; have := shape.header_le_total
    rw [built.packet_eq, packetWire]; unfold datagram4 byteAt
    rw [List.getElem?_take_of_lt (by omega)]
    exact shape.version_4

end IpLayerV4
