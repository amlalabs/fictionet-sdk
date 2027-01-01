import IpLayer.Lemmas.V6.Base.DecodeUpper
import IpLayer.Top.Inside.Arrive

/-! # An IPv6 packet that the host wrote to itself arrives

A packet as the host writes one for a transport has no extension header and is whole, so the host takes it in as it takes one from
the link. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerSend IpLayerOwedSource Machines
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

/-- The octets are a whole IPv6 packet for `protocol` without extension headers, and nothing after it. -/
structure Simple6 (b : List UInt8) (protocol : Nat) : Prop where
  formed : WellFormed6 b
  next : v6NextHeader b = protocol
  upper : UpperHeader protocol
  size : limit6 b = b.length

/-- The walk of its headers ends right after the IPv6 header. -/
theorem Simple6.accepted {cfg : HostConfig} {b : List UInt8} {n protocol position : Nat} (plain : Simple6 b n)
    (accepted : Accepted6 cfg b protocol position) : protocol = n ∧ position = 40 := by
  have ends := accepted.2.2
  have upper := plain.upper
  simp only [UpperHeader, List.mem_cons, List.not_mem_nil, or_false, not_or] at upper
  rw [walkFrom, show byteAt b 6 = n from plain.next, walk] at ends
  simp only [upper, false_and, or_self, ↓reduceIte] at ends
  split at ends <;> cases ends
  exact ⟨rfl, rfl⟩

/-- What is written for an upper layer right after the header is such a packet. -/
theorem simple6_of_encodes {cfg : Ipv6Config} {packet : Ipv6Packet} {b : List UInt8} (encodes : Ipv6Encodes cfg packet b)
    (upper : UpperHeader (v6NextHeader b)) : Simple6 b (v6NextHeader b) := by
  refine ⟨?_, rfl, upper, encodes.2.1.symm⟩
  have meaning := encodes.2.2.1
  unfold ipv6Meaning at meaning
  split at meaning
  · rename_i shape
    exact ⟨shape.1, shape.2.2, shape.2.1⟩
  · cases meaning

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState} {now : U64} {p : Slice U8}

/-- **A packet that the host wrote to itself is taken in.** What goes up from it is the packet itself. -/
theorem RoutedAt.arrive_simple6 (at_ : RoutedAt mem c₀ h s st) (forward : s.host.now.val ≤ (callNow now).val) {protocol : U8}
    (plain : Simple6 (wire p.val) protocol.val) (other : protocol.val ≠ 58)
    (self : st.ToSelf c₀ (callNow now).val (destination6 (wire p.val)))
    (back : st.ToSelf c₀ (callNow now).val (source6 (wire p.val))) :
    ∃ a host ev address, Host.arrive_local mem s.host now p = ok (a, host) ∧
      CameInsideAt mem c₀ h s st (callNow now) (.input (.ipv6 (wire p.val) false)) a host ev address ∧
      ∀ {n d}, a = .Up (.Upward (.Transport n d)) → wire d.packet.val = wire p.val := by
  obtain ⟨header, offset, decode, upper, -, short⟩ := decode6_upper plain.formed plain.next plain.upper
  obtain ⟨a, host, ev, address, run, came, -⟩ := at_.arrive_inside6 forward decode upper short self
    (fun icmp => absurd (congrArg UScalar.val icmp) other) fun _ => back
  refine ⟨a, host, ev, address, run, came, fun is => ?_⟩
  cases (came.handed is).1 with
  | six _ cut => rw [cut, plain.size, List.take_length]

end IpLayerTop
