import StackProofs.Acceptance.NextHop6

/-! # A frame with one message of Neighbor Discovery

`BringsNd` reads a frame by the rules of Ethernet, IPv6 and Neighbor Discovery. When the message is all that follows the IPv6
header (`NdAlone`), the frame brings that message (`NdAlone.brings`) and no other (`NdAlone.says`). -/

open Aeneas Aeneas.Std
open _root_.Link _root_.Link.Eth _root_.Link.Nd

set_option autoImplicit false

namespace StackAccept

/-- With Next Header 58 the message is all that follows the IPv6 header. -/
theorem message_alone {layer : Ipv6Layer} {packet icmp rest headers : Bytes} {sending first : Bool} {next extra : Nat}
    {route : Option Ip6} (chain : ExtensionChain layer packet icmp sending first next rest headers extra route) (is : next = 58) :
    icmp = rest := by
  cases chain with
  | upper => rfl
  | options _ _ _ _ _ _ _ other => omega
  | routing | authentication | esp => omega

/-- The octets are an Ethernet frame with an IPv6 header and the message `m`, of the kind `kind`, right behind it. -/
structure NdAlone (octets : Bytes) (kind : Kind) (m : Message) : Prop where
  ether : decodeFor .envelope true octets = .ok ⟨macAt octets 0, macAt octets 6, none, .typed etherTypeIPv6 (octets.drop 14)⟩
  whole : (octets.drop 14).take (40 + be16At (octets.drop 14) 4) = (octets.drop 14).take 40 ++ octets.drop 54
  header : ((octets.drop 14).take 40).length = 40
  version : byteAt ((octets.drop 14).take 40) 0 / 16 = 6
  length : be16At ((octets.drop 14).take 40) 4 = (octets.drop 54).length
  next : byteAt ((octets.drop 14).take 40) 6 = 58
  hops : byteAt ((octets.drop 14).take 40) 7 = 255
  source : ip6At ((octets.drop 14).take 40) 8 = ip6At octets 22
  destination : ip6At ((octets.drop 14).take 40) 24 = ip6At octets 38
  known : kindOf (byteAt (octets.drop 54) 0) = some kind
  sound : broken ⟨.host, fun _ => none, fun _ => false, fun _ => false, fun _ => false, none⟩ kind
    ⟨ip6At octets 22, ip6At octets 38, 255, [], 0, none⟩ (octets.drop 54) = []
  decoded : decodeFields kind (octets.drop 54) = some m

variable {frame : List U8} {kind : Kind} {m : Message}

theorem NdAlone.brings (alone : NdAlone (frame.map ofWire) kind m) : ∃ ip, BringsNd frame ip m := by
  refine ⟨⟨_, _, 255, [], 0, none⟩, ⟨.host, fun _ => none, fun _ => false, fun _ => false, fun _ => false, none⟩, ⟨macAt (frame.map ofWire) 0, macAt (frame.map ofWire) 6, none, .typed etherTypeIPv6 ((frame.map ofWire).drop 14)⟩, _,
    ⟨⟨.envelope, true, .inl alone.ether⟩, (fun _ tagged => nomatch tagged), _, rfl,
      ⟨_, _, none, alone.whole, alone.header, alone.version, alone.length, alone.hops, alone.source, alone.destination, ?_,
        by simp, rfl⟩, Option.isSome_iff_exists.mpr ⟨_, alone.known⟩⟩,
    ⟨by simp, by simp⟩, kind, alone.known, alone.sound, fun _ => rfl, alone.decoded⟩
  rw [alone.next]
  exact .upper true

theorem NdAlone.says (alone : NdAlone (frame.map ofWire) kind m) {ip : IpFields} {m' : Message} (brings : BringsNd frame ip m') :
    m' = m := by
  obtain ⟨_, _, icmp, ⟨reads, _, data, payload, packet, _⟩, _, kind', isKind, _, _, decoded⟩ := brings
  obtain rfl := reads.ok_unique ⟨.envelope, true, .inl alone.ether⟩
  cases payload
  obtain ⟨h, rest, route, split, long, _, _, _, _, _, chain, _⟩ := packet
  obtain ⟨rfl, rfl⟩ := List.append_inj (split.symm.trans alone.whole) (long.trans alone.header.symm)
  obtain rfl := message_alone chain alone.next
  obtain rfl := Option.some.inj (isKind.symm.trans alone.known)
  exact Option.some.inj (decoded.symm.trans alone.decoded)

end StackAccept
