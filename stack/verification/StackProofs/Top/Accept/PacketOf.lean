import StackProofs.Top.Accept.MessagesWire
import StackProofs.Top.Glue.PollNativeTransportRouteReceipt
import Ip.Facts.EncodeUnique

/-! # What is in the packet that carries a transport's request

IP's rules for sending (RFC 791 3.2, RFC 8200 3) fix the header and the data of the packet, and the next header, for each
request. `PacketOf` says it with the octet readers of `StackProofs.Acceptance.Wire`. -/

open Aeneas Aeneas.Std Result fictionet_core IpLayerWire
open fictionet_layer_ip IpLayerHost IpLayerSend IpLayerTop
open fictionet_interface_datagrams (IpSend)
open RfcFormIpReading (ipWire)
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackAccept

/-- The packet carries `octets` for `request`: behind its header, with the request's protocol and addresses. -/
def PacketOf (request : IpSend U32 Unit) (octets packet : List U8) : Prop :=
  let v6 := isV6 request.destination
  segmentIn v6 packet = octets ∧
  if v6 then
    octet packet 0 / 16 = 6 ∧ octet packet 6 = request.protocol.val ∧
      (packet.drop 8).take 16 = octetsOf request.source ∧ (packet.drop 24).take 16 = octetsOf request.destination
  else
    octet packet 0 / 16 = 4 ∧ word packet 2 = packet.length ∧ octet packet 9 = request.protocol.val ∧
      (packet.drop 12).take 4 = octetsOf request.source ∧ (packet.drop 16).take 4 = octetsOf request.destination

private theorem addr4_inj {a b : List UInt8} (la : a.length = 4) (lb : b.length = 4) (same : addr4 a = addr4 b) : a = b := by
  rw [← natBytes_addr4 a la, same, natBytes_addr4 b lb]

private theorem addr6_inj {a b : List UInt8} (la : a.length = 16) (lb : b.length = 16) (same : addr6 a = addr6 b) : a = b := by
  rw [← natBytes_addr6 a la, same, natBytes_addr6 b lb]

/-- An address field of the packet holds the address whose number it has. -/
private theorem field4 {packet : List U8} {at_ : Nat} {address : addresses.Address} (long : at_ + 4 ≤ packet.length)
    (four : (RfcFormIpReading.ipAddrOf address).length = 4)
    (same : BitVec.ofNat 32 (be32 (ipWire packet) at_) = addr4 (RfcFormIpReading.ipAddrOf address)) :
    (packet.drop at_).take 4 = octetsOf address := by
  have read : ipWire ((packet.drop at_).take 4) = RfcFormIpReading.ipAddrOf address :=
    addr4_inj (by simp; omega) four (by rw [← same, addr4, ← beNat_slice4]; simp [slice])
  exact ipWire_inj (read.trans (by cases address <;> rfl))

private theorem field6 {packet : List U8} {at_ : Nat} {address : addresses.Address} (long : at_ + 16 ≤ packet.length)
    (sixteen : (RfcFormIpReading.ipAddrOf address).length = 16)
    (same : BitVec.ofNat 128 (beNat (ipWire packet) at_ 16) = addr6 (RfcFormIpReading.ipAddrOf address)) :
    (packet.drop at_).take 16 = octetsOf address := by
  have read : ipWire ((packet.drop at_).take 16) = RfcFormIpReading.ipAddrOf address :=
    addr6_inj (by simp; omega) sixteen (by
      rw [← same, addr6]
      simp [beNat, List.range_succ, byteAt, List.getElem?_take, List.getElem?_drop])
  exact ipWire_inj (read.trans (by cases address <;> rfl))

/-- The octets of a datagram for the request. -/
private theorem packetOf_encodes4 {request : IpSend U32 Unit} {octets packet : List U8} {d : Ipv4Datagram}
    (v4 : isV6 request.destination = false) (encodes : Ipv4Encodes d (ipWire packet))
    (sourceLen : (RfcFormIpReading.ipAddrOf request.source).length = 4)
    (destinationLen : (RfcFormIpReading.ipAddrOf request.destination).length = 4)
    (source : d.header.src = addr4 (RfcFormIpReading.ipAddrOf request.source))
    (destination : d.header.dst = addr4 (RfcFormIpReading.ipAddrOf request.destination))
    (protocol : d.header.protocol.toNat = request.protocol.val) (payload : d.payload = ipWire octets) :
    PacketOf request octets packet := by
  obtain ⟨valid, length, -, -, meaning⟩ := encodes
  obtain ⟨least, -, -, -, -, _, -, rfl⟩ := Witness.meaning_parts meaning
  have version : v4Version (ipWire packet) = 4 := by
    by_contra other
    exact valid .badVersion ⟨Nat.le_trans (by decide) least, other⟩
  rw [ipWire_length] at length least
  unfold PacketOf
  simp only [v4, Bool.false_eq_true, ↓reduceIte]
  refine ⟨ipWire_inj ?_, ?_, ?_, ?_, field4 (by omega) sourceLen source, field4 (by omega) destinationLen destination⟩
  · rw [← payload]
    simp only [segmentIn, Bool.false_eq_true, ↓reduceIte, ipWire_drop, slice, v4HeaderLen, v4Ihl, byteAt_ipWire]
    exact (List.take_of_length_le (by simp [length])).symm
  · rwa [v4Version, byteAt_ipWire] at version
  · rw [← be16_ipWire]; exact length.symm
  · rwa [BitVec.toNat_ofNat, v4Protocol, byteAt_ipWire, Nat.mod_eq_of_lt (octet_lt ..)] at protocol

/-- A chain with no extension header ends at the header the fixed header names. -/
private theorem next_header {cfg : Ipv6Config} {b : List UInt8} {protocol offset : Nat}
    (none_ : (ipv6Walk cfg b).exts = []) (upper : (ipv6Walk cfg b).result = .ok (.upper protocol offset)) :
    v6NextHeader b = protocol := by
  unfold ipv6Walk at none_ upper
  split at none_
  · simp_all only [and_self, ↓reduceIte]
    grind
  · rename_i plain
    rw [ite_eq_right plain] at upper
    unfold walkChain at none_ upper
    grind

private theorem packetOf_encodes6 {request : IpSend U32 Unit} {octets packet : List U8} {cfg : Ipv6Config} {q : Ipv6Packet}
    (v6 : isV6 request.destination = true) (encodes : Ipv6Encodes cfg q (ipWire packet))
    (sourceLen : (RfcFormIpReading.ipAddrOf request.source).length = 16)
    (destinationLen : (RfcFormIpReading.ipAddrOf request.destination).length = 16)
    (tail : q.tail = .upper request.protocol.val 40) (plain : q.exts = [])
    (source : q.header.src = addr6 (RfcFormIpReading.ipAddrOf request.source))
    (destination : q.header.dst = addr6 (RfcFormIpReading.ipAddrOf request.destination)) (body : q.body = ipWire octets) :
    PacketOf request octets packet := by
  obtain ⟨-, length, meaning, -⟩ := encodes
  unfold ipv6Meaning at meaning
  split at meaning
  · rename_i fixed
    obtain ⟨least, -, version⟩ := fixed
    split at meaning
    · rename_i walked
      cases meaning
      dsimp only at tail plain source destination body
      subst tail
      rw [ipWire_length] at length least
      unfold PacketOf
      simp only [v6, ↓reduceIte]
      refine ⟨ipWire_inj ?_, ?_, ?_, field6 (by omega) sourceLen source, field6 (by omega) destinationLen destination⟩
      · rw [← body]
        simp only [segmentIn, ↓reduceIte, ipWire_drop, slice, Ipv6Tail.offset]
        exact (List.take_of_length_le (by simp [length])).symm
      · rwa [v6Version, byteAt_ipWire] at version
      · rw [← byteAt_ipWire]; exact next_header plain walked
    · cases meaning
  · cases meaning

/-- **The packet of a send that IP's rules take holds what the transport asked for.** -/
theorem _root_.StackGlue.Poll.NativeTransportFrameEvent.packetOf {c₀ : fictionet_layer_ip.Config} {before after : IpEvolvedState}
    {event : IpNativeRoutedEv} {now lookup : Nat} {request : IpSend U32 Unit} {octets packet : List U8}
    {hop : List UInt8} {tos : Nat}
    (is : StackGlue.Poll.NativeTransportFrameEvent now lookup (sendOf request (wire octets)) ⟨hop, wire packet, tos⟩ event)
    (step : IpNativeRoutedStep c₀ before event after) : PacketOf request octets packet := by
  have family : (sendOf request (wire octets)).ipv6 = isV6 request.destination := by
    cases is6 : request.destination <;> simp [RfcFormIpReading.ipSendOf, isV6, is6]
  cases is with
  | v4 _ _ dg =>
    have sent : ∃ cfg q q', Whole.Step cfg ipChoices q
        (.send4 now 0 (sendOf request (wire octets)) (.sent hop [dg]) [⟨hop, wire packet, tos⟩] .sent) q' := by
      obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, ⟨-, ⟨_, sends, rfl⟩, rfl⟩ | ⟨-, _, _, _, _, -, -, ⟨_, sends, rfl⟩, -, -, rfl⟩⟩ := step.1
      · exact ⟨_, _, _, sends⟩
      · exact ⟨_, _, _, sends⟩
    obtain ⟨_, _, _, -, _, ⟨_, -, d, ⟨built, -, -, -⟩, whole⟩, hands, -⟩ := sent
    obtain ⟨-, encodes, -⟩ := hands.2 _ (List.mem_singleton.mpr rfl)
    obtain ⟨v4, sourceLen, destinationLen, source, destination, protocol, -, -, -, -, -, payload, -⟩ := built
    have same : dg.header.src = d.header.src ∧ dg.header.dst = d.header.dst ∧ dg.header.protocol = d.header.protocol ∧
        dg.payload = d.payload := by
      rcases whole with ⟨-, one⟩ | ⟨-, -, -, -, -, one⟩ | ⟨-, -, -, -, -, folded, each⟩
      · cases one; exact ⟨rfl, rfl, rfl, rfl⟩
      · cases one; exact ⟨rfl, rfl, rfl, rfl⟩
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, protocol, source, destination, -⟩ := each 0 dg rfl
        exact ⟨source, destination, protocol, by simpa using folded⟩
    exact packetOf_encodes4 (family ▸ v4) encodes sourceLen destinationLen (same.1.trans source) (same.2.1.trans destination)
      (same.2.2.1 ▸ protocol) (same.2.2.2.trans payload)
  | v6 =>
    obtain ⟨_, _, _, _, -, -, -, -, ⟨_, sends, rfl⟩, rfl⟩ := step.1
    obtain ⟨v6, -, -, -, -, _, _, ⟨no, -⟩ | ⟨_, same, built, -⟩ | ⟨-, -, _, _, _, _, _, -, -, many, count, -⟩, -⟩ := sends
    · cases no
    · cases same
      obtain ⟨-, sourceLen, destinationLen, -, _, _, encodes, -, tail, -, plain, source, destination, -, -, body, -⟩ := built
      obtain ⟨none_, rfl⟩ := plain rfl
      exact packetOf_encodes6 (family ▸ v6) encodes sourceLen destinationLen tail none_ source destination body
    · obtain ⟨_, two, pieces, -⟩ := many
      rw [pieces, ← count] at two
      exact absurd two (by simp)

end StackAccept
