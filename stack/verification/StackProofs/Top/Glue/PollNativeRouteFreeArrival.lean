import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtu
import StackProofs.Top.Glue.PollNativeEmptyRoutesInductiveSpec
import StackProofs.Top.Glue.PollNativeRouteFreeArrival6

/-! # Anything arrives from below, on a host with no static route

Any IPv6 packet arrives by IP's own theorems. On a link with an MTU below 576 an IPv4 packet to the host is the
premise `IpNativeLowMtuPacketObligation`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop
open IpLayerV4 (castOf)
open FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
  {ctor : Whole.State → Prop} {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}

/-- **Any packet or notice from below arrives**, on a link of any MTU. -/
theorem ipNativeEmptyRoutesRel_arrive (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8))
    (rel : IpNativeEmptyRoutesRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h)
    (admitted : s.host.now.val ≤ callTime now)
    (fit : match b with | .Parameters _ | .Address _ => SixFitBounds s | _ => True)
    (low : c₀.mtu.val < 576 → IpNativeLowMtuPacketObligation R MB c₀ e4₀ g4 g6 six₀ ctor) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now b := by
  obtain ⟨⟨c, e4, e6, r4, r6, st, atSt⟩, empty4, empty6⟩ := rel
  obtain rfl : r4 = [] := atSt.inv.routes4Take.symm.trans empty4
  obtain rfl : r6 = [] := atSt.inv.routes6Take.symm.trans empty6
  cases b with
  | Packet packet =>
    cases packet with
    | Ipv4 p link =>
      by_cases high : 576 ≤ c₀.mtu.val
      · exact ipNativeEvolvedRel_arrive_v4_of_ge_576 now p link atSt high .of_empty_routes
      by_cases taken : Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link) ∨
          s.host.acquiring4 ≠ .No
      · exact (low (by omega)).v4Addressed now p link atSt (by omega) .of_empty_routes taken
      · obtain ⟨other, configured⟩ := not_or.mp taken
        exact ipNativeEvolvedAt_arrive_v4_unaddressed_of_lt_576 (plain4 := .inr rfl) now p link atSt (by omega)
          (not_not.mp configured) other
    | Ipv6 p group => exact atSt.arrive_v6 now p group admitted
    | Failure f => exact ipNativeEvolvedRel_notice_failure now f ⟨_, _, _, _, _, _, atSt⟩
  | Unreachable u => exact ipNativeEvolvedRel_notice_unreachable now u ⟨_, _, _, _, _, _, atSt⟩
  | Parameters p => exact ipNativeEvolvedRel_notice_parameters now p (fun _ => fit) ⟨_, _, _, _, _, _, atSt⟩
  | Address r => exact ipNativeEvolvedRel_notice_address now r fit ⟨_, _, _, _, _, _, atSt⟩

#print axioms ipNativeEmptyRoutesRel_arrive

end StackGlue.Poll
