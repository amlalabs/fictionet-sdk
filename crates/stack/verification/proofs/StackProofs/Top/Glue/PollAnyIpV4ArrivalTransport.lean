import StackProofs.Top.Glue.PollAnyIpV4Arrival
import StackProofs.Top.Glue.PollAnyIpV4Held
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4View

/-! # An IPv4 datagram handed up at an address the host only takes in

The record handed up is the one of the host that holds the address beside its own (`AcceptedAs4`). -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32}
  {g6 : List U128} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {s : StackDriven.IpState im} {q : Whole.State}

/-- The datagram handed up for an address taken in, read at the wider host. -/
theorem native_datagram_taken (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) {p : Slice U8}
    {header : fictionet_proto_ip.ipv4.Header} (info : TakenPost p header)
    {link : fictionet_interface_packets.LinkCast} {d : U32}
    (named : (takenFor4 s.host (wire p.val)).v4 = some d)
    (addressed : Addressed4 (hostTaking4 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val) (castOf link))
    (unicast : link ≠ .Broadcast) (whole : Whole4 (wire p.val)) (transport : v4Protocol (wire p.val) ≠ 1)
    {packet : Slice U8} (packetWire : wire packet.val = datagram4 (wire p.val)) :
    ∃ dg specific interfaces, v4.datagram (ipMem im) s.host header .Ours link packet = ok dg ∧
      dg.packet = packet ∧
      SpecDest (hostTaking4 c e4 e6 g4 g6 s.host (wire p.val)) false (destination4 (wire p.val)) specific ∧
      InterfaceAddresses (hostTaking4 c e4 e6 g4 g6 s.host (wire p.val)) false interfaces ∧
      ReadDatagram4 dg (received4 (hostTaking4 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val) (castOf link)
        specific interfaces) := by
  have as_ : AcceptedAs4 c e4 s.host (wire p.val) (ownSources c) (withTaken4 e4 d) := .taken d named
  have valid := as_.config inv
  have beside := as_.host_eq inv
  have to_ : header.destination = d := by
    rw [(takenFor4_named.2.2 d named).1]; exact (word4_of info.destination_eq).symm
  have own : IsLocal4 (withTaken4 e4 d) header.destination := isLocal4_withTaken4.mpr (.inr (by rw [to_]))
  have accepted : Addressed4 (hostOf (ownSources c) (withTaken4 e4 d) e6 g4 g6) (wire p.val) (castOf link) := by
    rw [beside]; exact addressed
  obtain ⟨dg, post⟩ := datagram_spec (ipMem im) _ _ e6 g4 g6 valid s.host header .Ours (absurd rfl ·) link packet
    (wire p.val) info.well_formed whole transport packetWire info.header_len_eq info.total_len_eq info.source_eq
    info.destination_eq info.tos_eq (by nofun) (by nofun) accepted ⟨fun _ => ⟨accepted, own, unicast⟩, fun _ => rfl⟩
    ⟨fun no => (by cases no), fun no => absurd own no.2.2⟩
  obtain ⟨specific, interfaces, chosen, listed, read⟩ := post.received
  change SpecDest (hostOf (ownSources c) (withTaken4 e4 d) e6 g4 g6) _ _ _ at chosen
  change InterfaceAddresses (hostOf (ownSources c) (withTaken4 e4 d) e6 g4 g6) _ _ at listed
  change ReadDatagram4 _ (received4 (hostOf (ownSources c) (withTaken4 e4 d) e6 g4 g6) _ _ _ _) at read
  rw [beside] at chosen listed read
  exact ⟨dg, specific, interfaces, post.run, post.packet_eq, chosen, listed, read⟩

#print axioms native_datagram_taken

end StackGlue.Poll
