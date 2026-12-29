import LayerJoin.FromBelow
import LinkLayer.Top.Mtu.Ipv6Up
import IpLayer.Top.Join.V6UpFromBelow
import RfcFormTcpReading
import StackProofs.Lemmas.UdpJoin

/-! # TCP's arrival evidence from what came from below IP

TCP states its arrivals for an IPv6 datagram only on a device of IP MTU 0 or
at least 1280 (`tcpArrivalEvidence`, RFC 8200 §5: "every link in the
Internet [must] have an MTU of 1280 octets or greater"). IP never checks the
MTU of what it takes; the link hands an IPv6 packet up only on a device of
MTU at least 1280 (`LinkMtu.link_hands_ipv6_device_mtu`), and IP hands an
IPv6 datagram up only after it took an IPv6 packet from below
(`IpLayerTop.ip_v6_transport_from_below`).

* `linkV6Ok D x`: the record `x` the link hands IP is an IPv6 packet only on
  a device of MTU `D` at least 1280.
* `link_hands_v6_ok`: every record the link's relation hands up has it.
* `ip_hands_tcp_evidence`: every record IP hands up, in a state IP's relation
  relates and with every record it took from below having `linkV6Ok D`, has
  TCP's evidence on a device of MTU `D`.
* `ip_hands_transport_evidence`: the same with UDP's evidence too, the
  handoff fact `Machines.Calls.stack_reach_joined_below` asks of IP. -/

open Aeneas Aeneas.Std Result
open Machines Machines.Calls

set_option autoImplicit false

namespace StackTcpHandOff

/-- The record the link hands IP is an IPv6 packet only on a device of IP
MTU `D` at least 1280. -/
def linkV6Ok (D : U32) (x : fictionet_interface_packets.ToIp (Slice U8)) : Prop :=
  ∀ b m, x = .Packet (.Ipv6 b m) → 1280 ≤ D.val

/-- Every record the link's relation hands up is an IPv6 packet only on a
device of MTU at least 1280. -/
theorem link_hands_v6_ok {S : Type}
    (address : Aeneas.Std.Array U8 6#usize) (source : fictionet_core.entropy.NdSource) (bareIp : Bool)
    (sample : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20 → Aeneas.Std.U64 →
      Aeneas.Std.Result (Aeneas.Std.U64 × fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20))
    (keepMs unreachableMs : Aeneas.Std.U64) (upwardNotices : Aeneas.Std.Usize) (reachableBase : Aeneas.Std.U64)
    (routerPlaces noticePlaces : Nat) (deviceMtu : Aeneas.Std.U32)
    {Rel : S → List _root_.Link.Calls.Ev → LinkMtu.Crossed → Prop}
    (kept : ∀ ⦃s l h⦄, Rel s l h →
      Kept (_root_.Link.Calls.rfc (_root_.Link.Calls.linkLayerConfig address source bareIp sample keepMs
        unreachableMs upwardNotices reachableBase routerPlaces noticePlaces deviceMtu)) _root_.Link.Calls.linkReading l h) :
    HandsOff (fun s h => ∃ l, Rel s l h) (linkV6Ok deviceMtu) :=
  LinkMtu.link_hands_ipv6_device_mtu address source bareIp sample keepMs unreachableMs upwardNotices
    reachableBase routerPlaces noticePlaces deviceMtu kept

/-- **TCP's evidence from IP and the link.** Every record IP hands up, in a
state IP's relation relates, where every record IP took from below is an
IPv6 packet only on a device of MTU `D` at least 1280, has TCP's arrival
evidence on that device. -/
theorem ip_hands_tcp_evidence {S : Type} {H : FictionetSpec.Ip.Host.Whole.Hosts}
    {ch : FictionetSpec.Ip.Host.Whole.Choices}
    {Rel : S → List FictionetSpec.Ip.Host.Whole.Ev → List IpLayerTop.IpHistory → Prop}
    (kept : ∀ ⦃s l h⦄, Rel s l h →
      Kept (FictionetSpec.Ip.Host.Whole.wholeAnyIds4 H ch) RfcFormIpReading.ipReading l h) (D : U32) :
    HandsOff (fun s h => (∃ l, Rel s l h) ∧ FromBelow (linkV6Ok D) h)
      (TcpProtoSpec.HostCalls.tcpArrivalEvidence D) := by
  rintro s h x ⟨⟨l, rel⟩, fb⟩ mem
  match x, mem with
  | .Upward (.Transport pr dg), mem =>
    cases hep : dg.endpoints with
    | V4 a b => simp [TcpProtoSpec.HostCalls.tcpArrivalEvidence, hep]
    | V6 a b =>
      obtain ⟨bytes, mc, hb⟩ := IpLayerTop.ip_v6_transport_from_below kept rel mem hep
      simp only [TcpProtoSpec.HostCalls.tcpArrivalEvidence, hep, TcpProtoSpec.HostCalls.tcpV6Device]
      exact Or.inr (fb _ hb bytes mc rfl)
  | .Upward (.Error _ _), _ => trivial
  | .ProbeDue _ _, _ => trivial

/-- **Both transports' evidence**, the handoff fact the stack's own shape
asks of IP (`stack_reach_joined_below`, with TCP above UDP in `Pair Tcp
Udp`): TCP's from what came from below, UDP's from IP's relation alone. -/
theorem ip_hands_transport_evidence {S : Type} {H : FictionetSpec.Ip.Host.Whole.Hosts}
    {ch : FictionetSpec.Ip.Host.Whole.Choices}
    {Rel : S → List FictionetSpec.Ip.Host.Whole.Ev → List IpLayerTop.IpHistory → Prop}
    (kept : ∀ ⦃s l h⦄, Rel s l h →
      Kept (FictionetSpec.Ip.Host.Whole.wholeAnyIds4 H ch) RfcFormIpReading.ipReading l h) (D : U32) :
    HandsOff (fun s h => (∃ l, Rel s l h) ∧ FromBelow (linkV6Ok D) h)
      (fun x => evidenceOk (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence D)) x ∧
        evidenceOk (some Udp.Host.udpArrivalEvidence) x) :=
  fun s h x i mem => ⟨ip_hands_tcp_evidence kept D s h x i mem,
    (StackHeadlineJoin.ip_hands_udp_evidence kept s h x i.1 mem).2⟩

end StackTcpHandOff

#print axioms StackTcpHandOff.link_hands_v6_ok
#print axioms StackTcpHandOff.ip_hands_tcp_evidence
#print axioms StackTcpHandOff.ip_hands_transport_evidence
