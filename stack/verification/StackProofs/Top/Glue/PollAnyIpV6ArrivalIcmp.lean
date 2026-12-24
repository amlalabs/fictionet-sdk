import StackProofs.Top.Glue.PollAnyIpV6ArrivalHeld
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV6IcmpBody

/-! # An ICMPv6 message with `any_ip` on or off

A whole message to an address held, joined or taken in is delivered as the wider host delivers it: an
echo reply goes from the address asked, and an error goes up to its transport. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32}
  {g6 : List U128} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {s : StackDriven.IpState R MB} {q : Whole.State}

private theorem messageBind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (run : x = ok a) (rest : f a = r) : (do let y ← x; f y) = r := by rw [run, bind_ok, rest]

/-- The whole arrival of an ICMPv6 message on the routed native state: with a ring that stays full
nothing happens, and else it is one receipt of the wider host after the due reports and the clock. -/
theorem native_v6_arrive_icmp (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q) (now : U64)
    (admitted : s.host.now.val ≤ callTime now) (p : Slice U8) (mc : Bool)
    (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize)
    (decode : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok header))
    (tail : header.tail = .Upper 58#u8 offset) (bound : header.end.val ≤ U32.max)
    (accepted : Addressed6 (hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val)) :
    let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
    ∃ a next, v6.arrive (ipMem R MB) s now link p = ok (a, { s with host := next }) ∧
      ((a = .Done ∧ next = s.host ∧ (s.host.icmp.count.val ≤ s.host.icmp.len.val ∧ EchoAt6 (wire p.val) offset.val) ∧
        LeftOwed (ipMem R MB) s.host now) ∨
      Nonempty { delivery : RoutedIcmpV6Delivery c e4 e6 r4 r6 g4 g6 s q now link p a next
          (hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)) //
        redirOf delivery.checked.host = redirOf s.host }) := by
  dsimp only
  obtain ⟨wf, _, _, source, destination, _, _⟩ := decode6_readback p header decode
  obtain ⟨good, ours, sourceRun, destinationRun, meaning⟩ :=
    v6_ends_hostTaking6 inv wf.1 source destination
  obtain ⟨rfl, rfl⟩ := meaning.1 accepted
  obtain ⟨a, next, run, rest⟩ := native_v6_deliver_icmp_routed_taking (takenFor6_fits inv (wire p.val)) inv
    now admitted (if mc then .Multicast else .Unicast) p header offset decode tail bound accepted
  refine ⟨a, next, ?_, rest⟩
  rw [v6_arrive_delivers decode sourceRun destinationRun (by simp [tail]), tail]
  exact messageBind run rfl

#print axioms native_v6_arrive_icmp

end StackGlue.Poll
