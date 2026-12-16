import StackProofs.Top.Glue.PollAnyIpV6ArrivalError
import StackProofs.Top.Glue.PollNativeRoutedLiftParameterV6
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Arrive

/-! Native IPv6 decoder errors, fixed endpoint checks, and actual report dispatch. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The actual native failed decode either ends with an unchanged-state
drop or reaches the exact ring-settle and Parameter Problem continuation. -/
theorem native_v6_arrive_decode_error_dispatch
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (p : Slice U8) (mc : Bool) (refusal : fictionet_proto_ip.ipv6.Error)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Err refusal)) :
    let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
    (v6.arrive (ipMem R MB) s now link p = ok (.Done, s) ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) mc .none) q) ∨
    ∃ problem : v6.Problem,
      40 ≤ p.length ∧ v6Version (wire p.val) = 6 ∧
      Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val) ∧
      Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) (Ipv6Walk.spec6 refusal) ∧
      problem.code.val ≤ 3 ∧
      (Ipv6Walk.spec6 refusal).report = .parameterProblem problem.code.val problem.pointer.val ∧
      (problem.group = true ↔ ∃ pos, Ipv6Walk.spec6 refusal = .optionUnrecognized pos 2) ∧
      v6.arrive (ipMem R MB) s now link p =
        nativeV6ParameterArrival s now link p problem := by
  have law := native_v6_arrive_wrong inv now p mc refusal decode
  rwa [hostTaking6_plain inv] at law

end StackGlue.Poll
