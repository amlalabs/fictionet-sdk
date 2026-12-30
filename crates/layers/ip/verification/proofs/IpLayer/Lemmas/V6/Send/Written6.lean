import Ipv6Encoder
import IpLayer.Lemmas.Host.OwedSource
import IpLayer.Lemmas.Queue.Fragmentation6

/-! # An ICMPv6 message of the host leaves in fragments as the rules say -/

open IpLayerWire IpLayerQueue
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerV6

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

/-- The type of a message that the host may send. -/
theorem _root_.IpLayerTop.OwnMessage6.type {m : Bytes} {x : Icmp6Message} (own : IpLayerTop.OwnMessage6 x)
    (read : icmp6Meaning m = some x) : icmpType m = 1 ∨ icmpType m = 3 ∨ icmpType m = 4 ∨ icmpType m = 129 := by
  unfold icmp6Meaning at read
  dsimp only at read
  split_ifs at read <;> cases read <;> first | exact own.elim | grind

/-- Such a message whose data leave in pieces, none of them sent yet, is fragmented as RFC 8200 section 4.5 says. -/
theorem _root_.IpLayerTop.Written6.carries {cfg : HostConfig} {m : OwedMessage} {p : Ipv6Packet} {x : Icmp6Message}
    (written : IpLayerTop.Written6 p x m.bytes) (own : IpLayerTop.OwnMessage6 x) (cut : m.Fragmented)
    (some_ : m.piece ≠ 0) (start : m.gone = 0) {limit : Nat} (least : 1280 ≤ limit) (fits : 48 + m.piece ≤ limit) :
    Carries6Reply cfg limit m.bytes m.frames (some (BitVec.ofNat 32 m.identification)) := by
  have encodes := written.encodes (protocolConfig6 cfg)
  have meaning := encodes.fields.meaning
  have six : m.nextHop.length = 16 := by
    obtain ⟨-, formed, -⟩ | ⟨six, -⟩ := cut.datagram
    · have := formed.2.1
      have := IpLayerOwedSource.encodes6_version encodes
      omega
    · exact six
  have eight := cut.piece8
  have two := cut.two
  simp only [OwedMessage.header, six, Nat.reduceEqDiff, ↓reduceIte] at two
  refine cut.carries6 (by omega) start six encodes written.exts written.tail ?_ ?_ cut.numbered least fits ?_
  · have type := body_type meaning written.tail rfl (by have := own.type written.message; omega)
    have kind := own.type written.message
    rw [← type] at kind
    simp only [upperHeaderSize, nhIcmpv6, Nat.reduceEqDiff, or_self, ↓reduceIte]
    exact ite_eq_left (by omega)
  · have label := congrArg (·.flowLabel) (Ipv6Encoder.meaning_header _ _ _ meaning)
    have label := congrArg BitVec.toNat (written.flow_label.symm.trans label)
    have : v6FlowLabel m.bytes < 2 ^ 20 := Nat.mod_lt _ (by decide)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this] at label
    simpa using label.symm
  · simp only [OwedMessage.left, OwedMessage.header, six, start, Nat.reduceEqDiff, ↓reduceIte]
    omega

end IpLayerV6
