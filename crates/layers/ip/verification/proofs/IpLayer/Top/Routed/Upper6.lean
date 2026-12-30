import IpLayer.Lemmas.V6.Base.DecodeRead
import IpLayer.Lemmas.V6.Base.WalkErrors
import IpLayer.Lemmas.V6.Icmp.MessageType
import IpLayer.Top.Admission.Accept6
import IpLayer.Top.OverPadded

/-! # An IPv6 packet that decodes to an upper layer

No error ends its processing (`not_stops6_of_decode`), the rules' host reads the same upper layer, and it drops the
packet only when it is not addressed to it or has 2^32 octets (`Accepted6.not_dropped`). An ICMPv6 message is an Echo
Request by its type (`Accepted6.not_echo`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128} {taken : TakenAddress}
  {p : Slice U8} {header : fictionet_proto_ip.ipv6.Packet} {protocol : U8} {offset : Usize}

theorem not_stops6_of_decode
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header)) (upper : header.tail = .Upper protocol offset) (e : Ipv6Error) :
    ¬ Stops6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val) e := by
  obtain ⟨-, -, -, -, -, -, walk⟩ := decode6_readback p header decode
  rw [upper] at walk
  rintro ⟨has, stops, long, version, -⟩
  rcases (ipv6HasError_hostOf c e4 e6 g4 g6 (wire p.val) e).mp has with ⟨plain, -⟩ | ⟨-, -, -, field, ipsec, -⟩
  · exact refused_not_upper plain stops long version _ _ walk
  · rw [ipsecField, walk] at ipsec
    cases ipsec

private theorem walks_of_decode
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header)) :
    WalkAgrees (ipv6Walk Ipv6Walk.C (wire p.val)) (walked (hostOf c e4 e6 g4 g6) (wire p.val)) := by
  obtain ⟨whole, -, -, -, -, jumbo, -⟩ := decode6_readback p header decode
  exact walkChain_to_walkFrom c e4 e6 g4 g6 (wire p.val) whole.2.2 jumbo whole.1 whole.2.1
    (decode6_option_limit p header decode)

theorem walked_of_decode
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header)) (upper : header.tail = .Upper protocol offset) :
    walked (hostOf c e4 e6 g4 g6) (wire p.val) = .upper protocol.val offset.val := by
  obtain ⟨-, -, -, -, -, -, walk⟩ := decode6_readback p header decode
  rw [upper] at walk
  exact (walks_of_decode decode).upper _ _ walk

/-- The rules' host reads no next header where the decoder reads none. -/
theorem noNext_of_decode
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header)) (none_ : header.tail = .NoNext offset) :
    walked (hostOf c e4 e6 g4 g6) (wire p.val) = .noNext := by
  obtain ⟨-, -, -, -, -, -, walk⟩ := decode6_readback p header decode
  rw [none_] at walk
  exact (walks_of_decode decode).no_next _ walk

/-- A whole packet for this host that is read to an upper layer or to a fragment is not one to drop whatever it is. -/
theorem not_dropped6 {cfg : HostConfig} {loopback : Bool} {b : List UInt8} (well : WellFormed6 b)
    (addressed : Addressed6 cfg b)
    (read : (∃ protocol position, walked cfg b = .upper protocol position) ∨
      ∃ position field, walked cfg b = .fragment position field)
    (same : loopback = cfg.loopback) (small : limit6 b < 2 ^ 32) : ¬ Dropped6 cfg loopback b := by
  obtain ⟨long, version, whole⟩ := well
  subst same
  rintro ((less | ⟨-, -, less⟩) | bad | (foreign | ⟨off, here⟩) | over | none_ | large)
  · omega
  · have : 40 + v6PacketPayloadLength b ≤ b.length := whole
    omega
  · exact bad.2 version
  · exact foreign addressed
  · rw [addressed.2.2.2.2.2 here] at off; cases off
  · rcases read with ⟨_, _, walk⟩ | ⟨_, _, walk⟩ <;>
      rcases OverPadded6.not_read over with ⟨_, _, _, stop⟩ | stop <;> cases walk.symm.trans stop
  · rcases read with ⟨_, _, walk⟩ | ⟨_, _, walk⟩ <;> cases walk.symm.trans none_
  · omega

theorem _root_.FictionetSpec.Ip.Host.Accepted6.not_dropped {cfg : HostConfig} {b : List UInt8} {pr at_ : Nat}
    (accepted : Accepted6 cfg b pr at_) (small : limit6 b < 2 ^ 32) : ¬ Dropped6 cfg cfg.loopback b :=
  not_dropped6 accepted.1 accepted.2.1 (.inl ⟨_, _, accepted.2.2⟩) rfl small

/-- An ICMPv6 message of another type than 128 is no Echo Request. -/
theorem _root_.FictionetSpec.Ip.Host.Accepted6.not_echo {cfg : HostConfig} {b : List UInt8} {at_ : Nat}
    (accepted : Accepted6 cfg b 58 at_) (other : byteAt b at_ ≠ 128) : ¬ EchoRequest6 cfg b := by
  rintro ⟨position, here, -, -, _, _, _, _, means⟩
  cases accepted.2.2.symm.trans here
  obtain ⟨type, long⟩ := type_of_meaning means
  refine other ?_
  simpa [icmpType, byteAt, slice, List.getElem?_take, List.getElem?_drop,
    show 0 < limit6 b - at_ by simp [slice] at long; omega] using type

end IpLayerTop
