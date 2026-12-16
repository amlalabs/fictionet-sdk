import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV6Transport

/-! Native no-output IPv6 terminals on the routed whole-packet relation. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The actual IPv6 delivery terminal returns Done with no host mutation
for No Next Header, IPsec, and an upper payload past the native U32 bound. -/
theorem native_v6_arrive_terminal_routed
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (p : Slice U8) (mc : Bool)
    (header : fictionet_proto_ip.ipv6.Packet)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (addressed : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (terminal : (∃ at_, header.tail = .NoNext at_) ∨
      (∃ pr at_, header.tail = .Ipsec pr at_) ∨
      (∃ pr at_, header.tail = .Upper pr at_ ∧ U32.max < header.end.val)) :
    let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
    v6.arrive (ipMem R MB) s now link p = ok (.Done, s) ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) mc .none) q := by
  have law := native_v6_arrive_no_delivery inv now p mc header decode
    (by rw [hostTaking6_plain inv]; exact addressed) terminal
  rwa [hostTaking6_plain inv] at law

/-- The exact whole IPv6 no-output terminals record the native conditional
route clock update and their ordinary receive on the routed relation. -/
theorem ipNativeRoutedAt_arrive_v6_terminal
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (mc : Bool)
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hMono : r6 = [] ∨ s.host.now.val ≤ (callNow now).val)
    (header : fictionet_proto_ip.ipv6.Packet)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (addressed : Addressed6 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val))
    (terminal : (∃ at_, header.tail = .NoNext at_) ∨
      (∃ pr at_, header.tail = .Ipsec pr at_) ∨
      (∃ pr at_, header.tail = .Upper pr at_ ∧ U32.max < header.end.val)) :
    IpNativeRoutedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)) := by
  apply ipNativeRoutedAt_arrive_v6_done now p mc atSt hMono
  intro _ _ inv
  exact native_v6_arrive_terminal_routed inv (callNow now) p mc header decode addressed terminal

end StackGlue.Poll
