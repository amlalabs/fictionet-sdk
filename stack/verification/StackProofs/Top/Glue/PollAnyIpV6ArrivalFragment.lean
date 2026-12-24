import StackProofs.Top.Glue.PollAnyIpV6ArrivalHeld
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV6Gather

/-! # An IPv6 fragment with `any_ip` on or off

Each fragment is judged at its own arrival. One that the wider host accepts is gathered as that host
gathers it. If the route ends before the last fragment comes, that fragment is dropped, and what was
gathered ends by its time. -/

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

/-- A fragment that the wider host accepts goes on to gathering. -/
theorem native_v6_arrive_gathers (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (now : U64)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize)
    (decode : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok header))
    (tail : header.tail = .Fragment offset)
    (accepted : Addressed6 (hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val)) :
    v6.arrive (ipMem R MB) s now link p = v6.gather (ipMem R MB) s now link p header offset := by
  obtain ⟨wf, _, _, source, destination, _, _⟩ := native_v6_decode_ok_readback p header decode
  obtain ⟨good, ours, sourceRun, destinationRun, meaning⟩ :=
    v6_ends_hostTaking6 inv wf.1 source destination
  obtain ⟨rfl, rfl⟩ := meaning.1 accepted
  rw [v6_arrive_delivers decode sourceRun destinationRun (by simp [tail]), tail]

#print axioms native_v6_arrive_gathers

end StackGlue.Poll
