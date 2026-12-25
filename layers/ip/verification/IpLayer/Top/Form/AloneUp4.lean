import IpLayer.Lemmas.SpecFields.Read4
import IpLayer.Lemmas.SpecFields.WireFacts

/-! # The classes of an IPv4 datagram between two hosts

`ReadDatagram4.alone`: a datagram that came to this host alone, from an address that is no broadcast address, no group
and no anycast address, says so to the transports. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace IpLayerV4

theorem ReadDatagram4.alone {d : fictionet_interface_datagrams.Datagram (Slice U8)} {r : FictionetSpec.Ip.Host.Received}
    (read : ReadDatagram4 d r) {source destination : U32} (ends : d.endpoints = .V4 source destination)
    (own : d.specific ≠ .Acquiring) (link : d.link = .Unicast) (narrow : d.directed_broadcast = false)
    (from_ : d.source_directed_broadcast = false) (one : d.source_anycast = false) (to_ : destination.val / 2 ^ 28 < 14)
    (notAll : source.val ≠ 2 ^ 32 - 1) (noGroup : source.val / 2 ^ 28 ≠ 14) :
    d.delivery = .Unicast ∧ d.source_class = if source.val / 2 ^ 24 = 0 then .Unspecified else .Unicast := by
  have delivered := read.fields.classified own
  obtain ⟨-, -, class_, -⟩ := read.fields.wire
  rw [ends, link, narrow, IpLayerWireFacts.delivery4_unicast_below _ _ to_] at delivered
  rw [ends, from_, one, IpLayerWireFacts.source_class4_unicast _ _ notAll noGroup] at class_
  exact ⟨(Library.ok_inj delivered).symm, (Library.ok_inj class_).symm⟩

#print axioms ReadDatagram4.alone

end IpLayerV4
