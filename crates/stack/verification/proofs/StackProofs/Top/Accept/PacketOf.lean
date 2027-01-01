import IpLayer.Lemmas.SpecFields.NextHeader6
import IpLayer.Top.Form.RunsBeside
import IpLayer.Top.Runs.Routed
import IpLayer.Top.Error4.Key
import StackProofs.Top.Accept.MessagesWire
import StackProofs.Top.Glue.PollNetTraceStepsMade
import StackProofs.Top.Glue.PollNativeUnifiedIpWrap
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

/-- The packet carries `octets` for `request`: behind its header, with the request's protocol and addresses. The IP options that stand
in front of them are in the header. -/
def PacketOf (request : IpSend U32 fictionet_interface_datagrams.Leading) (octets packet : List U8) : Prop :=
  let v6 := isV6 request.destination
  segmentIn v6 packet = octets.drop (Whole.optionsLength request.options.len.val (ipWire octets)) ∧
  if v6 then
    octet packet 0 / 16 = 6 ∧ octet packet 6 = request.protocol.val ∧
      (packet.drop 8).take 16 = octetsOf request.source ∧ (packet.drop 24).take 16 = octetsOf request.destination
  else
    octet packet 0 / 16 = 4 ∧ word packet 2 = packet.length ∧ octet packet 9 = request.protocol.val ∧ word packet 6 % 2 ^ 13 = 0 ∧
      (packet.drop 12).take 4 = octetsOf request.source ∧ (packet.drop 16).take 4 = octetsOf request.destination

/-- Without IP options the segment is the octets. -/
theorem PacketOf.segment {request : IpSend U32 fictionet_interface_datagrams.Leading} {octets packet : List U8}
    (holds : PacketOf request octets packet) (bare : request.options.len = 0#u8) :
    segmentIn (isV6 request.destination) packet = octets :=
  holds.1.trans (by simp [bare, Whole.optionsLength])

private theorem addr4_inj {a b : List UInt8} (la : a.length = 4) (lb : b.length = 4) (same : addr4 a = addr4 b) : a = b := by
  rw [← natBytes_addr4 a la, same, natBytes_addr4 b lb]

private theorem addr6_inj {a b : List UInt8} (la : a.length = 16) (lb : b.length = 16) (same : addr6 a = addr6 b) : a = b := by
  rw [← natBytes_addr6 a la, same, natBytes_addr6 b lb]

private theorem sendOf_ipv6 (request : IpSend U32 fictionet_interface_datagrams.Leading) (octets : List U8) :
    (sendOf request (wire octets)).ipv6 = isV6 request.destination := by
  cases is : request.destination <;> simp [RfcFormIpReading.ipSendOf, isV6, is]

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
private theorem packetOf_encodes4 {request : IpSend U32 fictionet_interface_datagrams.Leading} {octets packet : List U8} {d : Ipv4Datagram}
    (v4 : isV6 request.destination = false) (encodes : Ipv4Encodes d (ipWire packet))
    (sourceLen : (RfcFormIpReading.ipAddrOf request.source).length = 4)
    (destinationLen : (RfcFormIpReading.ipAddrOf request.destination).length = 4)
    (source : d.header.src = addr4 (RfcFormIpReading.ipAddrOf request.source))
    (destination : d.header.dst = addr4 (RfcFormIpReading.ipAddrOf request.destination))
    (protocol : d.header.protocol.toNat = request.protocol.val) (whole : d.header.fragmentOffset.toNat = 0)
        (payload : d.payload = (sendOf request (wire octets)).payload) :
    PacketOf request octets packet := by
  obtain ⟨valid, length, -, -, meaning⟩ := encodes
  obtain ⟨least, -, -, -, -, _, -, rfl⟩ := Witness.meaning_parts meaning
  have version : v4Version (ipWire packet) = 4 := by
    by_contra other
    exact valid .badVersion ⟨Nat.le_trans (by decide) least, other⟩
  rw [ipWire_length] at length least
  unfold PacketOf
  simp only [v4, Bool.false_eq_true, ↓reduceIte]
  refine ⟨ipWire_inj ?_, ?_, ?_, ?_, ?_, field4 (by omega) sourceLen source, field4 (by omega) destinationLen destination⟩
  · refine .trans ?_ (payload.trans (ipWire_drop ..).symm)
    simp only [segmentIn, Bool.false_eq_true, ↓reduceIte, ipWire_drop, slice, v4HeaderLen, v4Ihl, byteAt_ipWire]
    exact (List.take_of_length_le (by simp [length])).symm
  · rwa [v4Version, byteAt_ipWire] at version
  · rw [← be16_ipWire]; exact length.symm
  · rwa [BitVec.toNat_ofNat, v4Protocol, byteAt_ipWire, Nat.mod_eq_of_lt (octet_lt ..)] at protocol
  · rwa [BitVec.toNat_ofNat, v4FragmentOffset, be16_ipWire, Nat.mod_mod] at whole

private theorem packetOf_encodes6 {request : IpSend U32 fictionet_interface_datagrams.Leading} {octets packet : List U8} {cfg : Ipv6Config} {q : Ipv6Packet}
    (v6 : isV6 request.destination = true) (encodes : Ipv6Encodes cfg q (ipWire packet))
    (sourceLen : (RfcFormIpReading.ipAddrOf request.source).length = 16)
    (destinationLen : (RfcFormIpReading.ipAddrOf request.destination).length = 16)
    (tail : q.tail = .upper request.protocol.val 40) (plain : q.exts = [])
    (source : q.header.src = addr6 (RfcFormIpReading.ipAddrOf request.source))
    (destination : q.header.dst = addr6 (RfcFormIpReading.ipAddrOf request.destination)) (body : q.body = (sendOf request (wire octets)).payload) :
    PacketOf request octets packet := by
  have next := IpLayerWireFacts.encodes6_next encodes plain tail
  obtain ⟨-, length, meaning, -⟩ := encodes
  unfold ipv6Meaning at meaning
  split at meaning
  · rename_i fixed
    obtain ⟨least, -, version⟩ := fixed
    split at meaning
    · rename_i walked
      cases meaning
      dsimp only at tail source destination body
      subst tail
      rw [ipWire_length] at length least
      unfold PacketOf
      simp only [v6, ↓reduceIte]
      refine ⟨ipWire_inj ?_, ?_, ?_, field6 (by omega) sourceLen source, field6 (by omega) destinationLen destination⟩
      · refine .trans ?_ (body.trans (ipWire_drop ..).symm)
        simp only [segmentIn, ↓reduceIte, ipWire_drop, slice, Ipv6Tail.offset]
        exact (List.take_of_length_le (by simp [length])).symm
      · rwa [v6Version, byteAt_ipWire] at version
      · rw [← byteAt_ipWire]; exact next
    · cases meaning
  · cases meaning

/-- The one datagram of an IPv4 send that IP's rules take has the request's addresses, protocol, type of service and data. -/
private theorem datagram_send4 {cfg : HostConfig} {ch : Whole.Choices} {q q' : Whole.State} {now clock : Nat}
    {request : FictionetSpec.Ip.Host.Send} {frame : StackBoundary.Frame} {hop : List UInt8} {dg : Ipv4Datagram}
    (step : Whole.Step cfg ch q (.send4 now clock request (.sent hop [dg]) [frame] .sent) q') :
    request.ipv6 = false ∧ Ipv4Encodes dg frame.bytes ∧ request.source.length = 4 ∧ request.destination.length = 4 ∧
      dg.header.src = addr4 request.source ∧ dg.header.dst = addr4 request.destination ∧
      dg.header.protocol.toNat = request.protocol ∧ dg.header.tos.toNat = request.tos ∧
      dg.header.fragmentOffset.toNat = 0 ∧ dg.payload = request.payload := by
  obtain ⟨-, _, ⟨_, -, d, ⟨built, -, -, -⟩, whole⟩, hands, -⟩ := step
  obtain ⟨-, encodes, -⟩ := hands.2 _ (List.mem_singleton.mpr rfl)
  obtain ⟨v4, sourceLen, destinationLen, source, destination, protocol, tos, -, -, -, start, payload, -⟩ := built
  have same : dg.header.src = d.header.src ∧ dg.header.dst = d.header.dst ∧ dg.header.protocol = d.header.protocol ∧
      dg.header.tos = d.header.tos ∧ dg.header.fragmentOffset.toNat = 0 ∧ dg.payload = d.payload := by
    rcases whole with ⟨-, one⟩ | ⟨-, -, -, -, -, one⟩ | ⟨-, -, -, -, -, folded, each⟩
    · cases one; exact ⟨rfl, rfl, rfl, rfl, start, rfl⟩
    · cases one; exact ⟨rfl, rfl, rfl, rfl, start, rfl⟩
    · obtain ⟨-, -, -, offset, -, -, -, -, tos, -, -, -, -, protocol, source, destination, -⟩ := each 0 dg rfl
      exact ⟨source, destination, protocol, tos, by simpa [start] using offset, by simpa using folded⟩
  exact ⟨v4, encodes, sourceLen, destinationLen, same.1.trans source, same.2.1.trans destination, same.2.2.1 ▸ protocol,
    same.2.2.2.1 ▸ tos, same.2.2.2.2.1, same.2.2.2.2.2.trans payload⟩

/-- The one datagram of a send that IP's rules take holds what the transport asked for. -/
private theorem packetOf_send4 {cfg : HostConfig} {ch : Whole.Choices} {q q' : Whole.State} {now clock tos : Nat}
    {request : IpSend U32 fictionet_interface_datagrams.Leading} {octets packet : List U8} {hop : List UInt8} {dg : Ipv4Datagram}
    (step : Whole.Step cfg ch q (.send4 now clock (sendOf request (wire octets)) (.sent hop [dg]) [⟨hop, wire packet, tos⟩]
      .sent) q') : PacketOf request octets packet := by
  obtain ⟨v4, encodes, sourceLen, destinationLen, source, destination, protocol, -, start, payload⟩ := datagram_send4 step
  exact packetOf_encodes4 ((sendOf_ipv6 request octets).symm.trans v4) encodes sourceLen destinationLen source destination protocol
    start payload

private theorem packetOf_send6 {cfg : HostConfig} {ch : Whole.Choices} {q q' : Whole.State} {now tos : Nat}
    {request : IpSend U32 fictionet_interface_datagrams.Leading} {octets packet : List U8} {hop : List UInt8}
    (bare : isV6 request.destination = true → request.options.len = 0#u8)
    (step : Whole.Step cfg ch q (.send6 now (sendOf request (wire octets)) [⟨hop, wire packet, tos⟩] .sent) q') :
    PacketOf request octets packet := by
  obtain ⟨v6, -, -, -, -, _, _, ⟨no, -⟩ | ⟨_, same, built, -⟩ | ⟨-, -, _, _, _, _, _, -, -, many, count, -⟩, -⟩ := step
  · cases no
  · cases same
    obtain ⟨-, sourceLen, destinationLen, -, _, _, encodes, -, tail, -, plain, source, destination, -, -, body, -⟩ := built
    have six := (sendOf_ipv6 request octets).symm.trans v6
    have few : Whole.optionsLength request.options.len.val (wire octets) = 0 := by simp [bare six, Whole.optionsLength]
    obtain ⟨none_, rfl⟩ := plain ((congrArg (·.options) (IpLayerSend.sendOf_bare few)).trans (IpLayerSend.sendOf_none request))
    exact packetOf_encodes6 six encodes sourceLen destinationLen tail none_ source
      destination body
  · obtain ⟨_, two, pieces, -⟩ := many
    rw [pieces, ← count] at two
    exact absurd two (by simp)

/-- An IPv4 packet that IP makes for a request is a datagram with the request's addresses and type of service. -/
theorem _root_.IpLayerTop.WroteEvent.datagram4 {c₀ : fictionet_layer_ip.Config}
    {before after : IpEvolvedState} {event : IpNativeRoutedEv} {now : Nat} {redirect : Option (U32 × U32 × U8 × U32)}
    {address : TakenAddress} {request : FictionetSpec.Ip.Host.Send} {frame : StackBoundary.Frame} (v4 : request.ipv6 = false)
    (is : WroteEvent c₀ before redirect address now request frame event)
    (step : IpNativeRoutedStep c₀ before event after) :
    ∃ d, Ipv4Encodes d frame.bytes ∧ request.source.length = 4 ∧ request.destination.length = 4 ∧
      d.header.src = addr4 request.source ∧ d.header.dst = addr4 request.destination ∧
      d.header.tos.toNat = request.tos := by
  cases is with
  | v4 =>
    obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, ⟨_, ⟨_, sends, -⟩, -⟩, -⟩ := step.1
    obtain ⟨-, encodes, sourceLen, destinationLen, source, destination, -, tos, -⟩ := datagram_send4 sends
    exact ⟨_, encodes, sourceLen, destinationLen, source, destination, tos⟩
  | v6 =>
    obtain ⟨_, _, _, _, -, -, -, -, ⟨_, sends, rfl⟩, rfl⟩ := step.1
    cases v4.symm.trans sends.1

/-- Its path is the one the request names. -/
theorem _root_.IpLayerTop.WroteEvent.path4 {c₀ : fictionet_layer_ip.Config}
    {before after : IpEvolvedState} {event : IpNativeRoutedEv} {now : Nat} {redirect : Option (U32 × U32 × U8 × U32)}
    {address : TakenAddress} {request : FictionetSpec.Ip.Host.Send} {frame : StackBoundary.Frame} (v4 : request.ipv6 = false)
    (is : WroteEvent c₀ before redirect address now request frame event)
    (step : IpNativeRoutedStep c₀ before event after) : Whole.key4 frame.bytes = sendKey request := by
  obtain ⟨d, encodes, sourceLen, destinationLen, source, destination, tos⟩ := is.datagram4 v4 step
  rw [key4_of_carries4 (d := d) (f := { frame with tos := d.header.tos.toNat }) ⟨encodes, rfl⟩]
  simp only [Whole.key4Datagram, sendKey, v4, source, destination, tos, natBytes_addr4 _ sourceLen,
    natBytes_addr4 _ destinationLen]

/-- **The packet of a send that IP's rules take holds what the transport asked for.** -/
theorem _root_.IpLayerTop.WroteEvent.packetOf {c₀ : fictionet_layer_ip.Config} {before after : IpEvolvedState}
    {event : IpNativeRoutedEv} {now : Nat} {redirect : Option (U32 × U32 × U8 × U32)} {request : IpSend U32 fictionet_interface_datagrams.Leading}
    {octets packet : List U8} {hop : List UInt8} {tos : Nat} {address : TakenAddress}
    (is : WroteEvent c₀ before redirect address now (sendOf request (wire octets)) ⟨hop, wire packet, tos⟩ event)
    (bare : isV6 request.destination = true → request.options.len = 0#u8)
    (step : IpNativeRoutedStep c₀ before event after) : PacketOf request octets packet := by
  cases is with
  | v4 =>
    obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, ⟨_, ⟨_, sends, -⟩, -⟩, -⟩ := step.1
    exact packetOf_send4 sends
  | v6 =>
    obtain ⟨_, _, _, _, -, -, -, -, ⟨_, sends, rfl⟩, rfl⟩ := step.1
    exact packetOf_send6 bare sends

/-- **So does the packet of a unit that stayed inside the host.** -/
theorem _root_.StackGlue.Poll.WentInside.packetOf {c₀ : fictionet_layer_ip.Config} {e4₀ g4 g6 six₀}
    {log : List IpNativeRoutedEv} {last : IpEvolvedState} (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log last) {clock : U64}
    {request : IpSend U32 fictionet_interface_datagrams.Leading} {octets packet : List U8} (went : StackGlue.Poll.WentInside log clock request octets packet) :
    PacketOf request octets packet := by
  obtain ⟨_, _, _, among, is⟩ := went
  obtain ⟨_, _, rfl⟩ := List.append_of_mem among
  rw [List.append_cons] at runs
  obtain ⟨_, runs⟩ := runs_prefix runs
  obtain ⟨_, -, step⟩ := ipNativeRoutedRuns_snoc_inv runs
  obtain ⟨_, _, move, -⟩ := step.inside
  rcases is with ⟨_, rfl⟩ | ⟨bare, rfl⟩
  · exact packetOf_send4 (ch := ipChoices) move.step
  · exact packetOf_send6 (ch := ipChoices) (fun _ => bare) move.step

end StackAccept
