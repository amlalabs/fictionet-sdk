import Ipv6Encoder
import IpLayer.Inv.Counts6
import IpLayer.Lemmas.Queue.Fragmentation6
import IpLayer.Lemmas.V6.Icmp.MessageType
import IpLayer.Lemmas.V6.Send.V6SendSpec3

/-! # The frames of a message that `v6.send` owes

`V6SentMessage.goes`: each goes to the next hop and fits the path. `V6SentMessage.carries`: together they are the message
as the rules have an Echo Reply sent, and the counter gave the fragments their Identification. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerV6

variable {c : Config} {e6 : Addresses6} {gw to_ from_ : U128} {x : Icmp6Message} {d0 d1 d2 : Slice U8} {path : Nat}
  {i i' : id6.Identifications} {m : OwedMessage}

/-- The first octet of the upper-layer data stands at their offset. -/
private theorem body_type {cfg : Ipv6Config} {b : Bytes} {p : Ipv6Packet} (meaning : ipv6Meaning cfg b = some p)
    {next position kind : Nat}
    (tail : p.tail = .upper next position) (type : icmpType p.body = kind)
        (some_ : kind ≠ 0) : byteAt (b.drop position) 0 = kind := by
  unfold ipv6Meaning at meaning
  split at meaning
  case isFalse => cases meaning
  split at meaning
  case h_2 => cases meaning
  cases meaning
  dsimp only at tail type
  subst tail
  simp only [icmpType, slice, byteAt, List.getElem?_take, Ipv6Tail.offset] at type
  split at type
  · exact type
  · simp at type; omega

/-- What the message is when it does not go whole. -/
private theorem V6SentMessage.fragmented (sent : V6SentMessage c e6 gw to_ from_ x d0 d1 d2 path i i' m)
    (some_ : m.piece ≠ 0) :
    m.Fragmented ∧ m.nextHop.length = 16 ∧ path < m.left ∧ m.piece = (path - 8) / 8 * 8 := by
  have sound := sent.sound
  unfold OwedMessage.Sound at sound
  rw [ite_eq_right some_] at sound
  obtain ⟨_, _, next⟩ := sent.frame.goes.next_hop
  have six : m.nextHop.length = 16 := by rw [next, length_natBytes]
  have length := sent.frame.length_eq
  obtain ⟨_, whole, _⟩ | ⟨long, cut, _⟩ := sent.leaves
  · exact absurd whole some_
  · refine ⟨sound, six, ?_, cut⟩
    simp only [OwedMessage.left, OwedMessage.header, six, sent.gone, Nat.reduceEqDiff, ↓reduceIte]
    omega

/-- Every frame goes to the next hop and fits the path. -/
theorem V6SentMessage.goes (sent : V6SentMessage c e6 gw to_ from_ x d0 d1 d2 path i i' m) (least : 16 ≤ path) :
    ∀ f ∈ m.frames, Goes6 e6 gw to_ f ∧ f.bytes.length ≤ path + 40 := by
  intro f there
  have goes := sent.frame.goes
  by_cases whole : m.piece = 0
  · obtain rfl : f = m.toFrame := by simpa [OwedMessage.frames_whole whole] using there
    have length := sent.frame.length_eq
    obtain ⟨fits, _⟩ | ⟨long, cut, _⟩ := sent.leaves
    · exact ⟨goes, by omega⟩
    · omega
  · obtain ⟨-, six, long, size⟩ := sent.fragmented whole
    rw [OwedMessage.frames_range m whole (by omega), List.mem_map] at there
    obtain ⟨k, _, rfl⟩ := there
    have octets : (m.later k).fragment.bytes = fragment6 m.bytes m.identification (m.later k).gone
        (min (m.later k).left m.piece) := by
      simp [OwedMessage.fragment, OwedMessage.later, six]
    have fields := OwedMessage.fragment6_fields m.bytes m.identification (m.later k).gone (min (m.later k).left m.piece)
    rw [← octets] at fields
    refine ⟨⟨fields.long, fields.version, rfl, fields.destination.trans goes.destination, fields.traffic, goes.next_hop⟩, ?_⟩
    rw [octets]
    simp only [fragment6, slice, List.length_append, length_natBytes, List.length_take]
    omega

/-- The frames are the Echo Reply `m.bytes` as the rules have it sent on a path that takes `path` octets after the IPv6
header, and the counter goes on: a reply in fragments, on a link IPv6 runs on, took the next Identification. -/
theorem V6SentMessage.carries {cfg : HostConfig} {identifier sequence : BitVec 16} {data : Bytes}
    (sent : V6SentMessage c e6 gw to_ from_ (.echoReply 0 identifier sequence data) d0 d1 d2 path i i' m)
    (least : 1240 ≤ path) {past : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × Bytes)}
    (counts : IpLayerId6.Counts6 i past) (now : Nat) :
    ∃ identification, Carries6Reply cfg (path + 40) m.bytes m.frames identification ∧
      IpLayerId6.Counts6 i' (past ++ match identification with
        | none => []
        | some taken => [(now, from_.bv, to_.bv, taken, m.bytes)]) := by
  have length := sent.frame.length_eq
  by_cases whole : m.piece = 0
  · obtain ⟨fits, _, same⟩ | ⟨long, cut, _⟩ := sent.leaves
    · refine ⟨none, .inl ⟨rfl, _, OwedMessage.frames_whole whole, rfl, by omega, ?_⟩, by simpa [same] using counts⟩
      rw [sent.frame.goes.tos, sent.frame.goes.traffic_class]
    · omega
  · obtain ⟨cut, six, long, size⟩ := sent.fragmented whole
    obtain ⟨_, none_, _⟩ | ⟨_, _, identification, taken, took⟩ := sent.leaves
    · exact absurd none_ whole
    obtain ⟨pk, packet⟩ := sent.frame.packet
    have meaning := (packet.encodes (protocolConfig6 cfg)).fields.meaning
    have small : m.identification < 2 ^ 32 := by rw [taken]; exact identification.bv.isLt
    refine ⟨_, cut.carries6 (by omega) sent.gone six (packet.encodes _) packet.exts_eq packet.tail_eq ?_ ?_ small (by omega)
      (by omega) (by omega), ?_⟩
    · have type := body_type meaning packet.tail_eq (type_of_meaning packet.body_encodes.2.1) (by decide)
      simp [upperHeaderSize, nhIcmpv6, type]
    · have label := congrArg (·.flowLabel) (Ipv6Encoder.meaning_header _ _ _ meaning)
      have label := congrArg BitVec.toNat (packet.flow_label_eq.symm.trans label)
      have : v6FlowLabel m.bytes < 2 ^ 20 := Nat.mod_lt _ (by decide)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this] at label
      simpa using label.symm
    · rw [taken]
      simpa using counts.next took now m.bytes

end IpLayerV6
