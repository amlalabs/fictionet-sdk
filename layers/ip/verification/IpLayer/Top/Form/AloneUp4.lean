import IpLayer.Lemmas.SpecFields.Read4
import IpLayer.Lemmas.SpecFields.WireFacts
import IpLayer.Lemmas.V4.Base.Datagram
import IpLayer.Lemmas.V4.Base.V4IcmpWriteOk

/-! # The classes of an IPv4 datagram between two hosts

`Received4Read.addresses`: the endpoints handed up are the addresses of the packet. `Received4Read.alone`: a datagram
that came to this host alone, from an address that is no broadcast address, no group and no anycast address, says so to
the transports. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerV4

variable {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {w : List UInt8}
  {link : fictionet_interface_packets.LinkCast} {d : fictionet_interface_datagrams.Datagram (Slice U8)}
  {specific : Option (List UInt8)} {interfaces : List (List UInt8)}

theorem Received4Read.addresses (read : Received4Read c e4 e6 g4 g6 w link d specific interfaces) :
    ∃ source destination, d.endpoints = .V4 source destination ∧ natBytes 4 source.val = source4 (wire d.packet.val) ∧
      natBytes 4 destination.val = destination4 (wire d.packet.val) := by
  obtain ⟨source, destination, ends⟩ := read.read.fields.endpoints
  obtain ⟨here, -⟩ := read.read.fields.wire
  rw [ends] at here
  exact ⟨source, destination, ends, here.2.1, here.2.2.1⟩

theorem Received4Read.alone (read : Received4Read c e4 e6 g4 g6 w link d specific interfaces) (cast : d.link = .Unicast)
    (same : wire d.packet.val = w) {source destination : U32} (ends : d.endpoints = .V4 source destination)
    (notHere : (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 destination.val) = false)
    (notFrom : (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 source.val) = false)
    (notTo : broadcastTo4 (hostOf c e4 e6 g4 g6) (natBytes 4 destination.val) = false)
    (some_ : destination.val ≠ 0) (low : destination.val / 2 ^ 28 < 14)
    (notAll : source.val ≠ 2 ^ 32 - 1) (noGroup : source.val / 2 ^ 28 ≠ 14) :
    d.specific ≠ .Acquiring ∧ d.directed_broadcast = false ∧ d.delivery = .Unicast ∧
      d.source_class = if source.val / 2 ^ 24 = 0 then .Unspecified else .Unicast := by
  have fields := read.read.fields
  obtain ⟨_, _, ends', from_, to_⟩ := read.addresses
  cases ends.symm.trans ends'
  rw [same] at from_ to_
  have narrow : d.directed_broadcast = false := by
    rw [← fields.directed_broadcast_eq]
    change ((hostOf c e4 e6 g4 g6).broadcast4 (destination4 w) || zero4 (destination4 w)) = false
    rw [← to_, notHere, Bool.false_or, Bool.eq_false_iff, Ne, zero4_natBytes]
    exact some_
  have broad : d.source_directed_broadcast = false := by
    rw [← fields.source_directed_broadcast_eq]
    change (hostOf c e4 e6 g4 g6).broadcast4 (source4 w) = false
    rw [← from_, notFrom]
  have own : d.specific ≠ .Acquiring := fun acquiring => by
    have named := read.spec_dest
    have reads : specific = specOf _ d.specific := fields.specific_eq
    rw [reads, acquiring] at named
    unfold SpecDest specOf at named
    rw [← to_, notTo, Bool.eq_false_iff.mpr (mt (multicast4_natBytes _).mp (by omega))] at named
    simp at named
  have delivered := fields.classified own
  obtain ⟨-, -, class_, -⟩ := fields.wire
  rw [ends, cast, narrow, IpLayerWireFacts.delivery4_unicast_below _ _ low] at delivered
  rw [ends, broad, ← fields.source_anycast_eq] at class_
  exact ⟨own, narrow, (Library.ok_inj delivered).symm,
    (Library.ok_inj ((IpLayerWireFacts.source_class4_unicast _ _ notAll noGroup).symm.trans class_)).symm⟩

end IpLayerV4
