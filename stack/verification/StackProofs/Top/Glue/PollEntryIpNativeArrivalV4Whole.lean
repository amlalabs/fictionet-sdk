import StackProofs.Top.Glue.PollEntryIpNativeArrivalEchoEntry
import StackProofs.Top.Glue.PollEntryIpNativeArrivalRedirectEntry
import StackProofs.Top.Glue.PollEntryIpNativeArrivalV4Transport

open Aeneas Aeneas.Std
open fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Whole addressed IPv4 arrivals at low MTU refine the native histories under
the public route readiness conditions, including blocked Echo and Redirect. -/
theorem ipNativeEvolvedAt_arrive_v4_whole_of_lt_576
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (low : c₀.mtu.val < 576)
    (ready : IpEvolvedArriveReady c e4 r4 r6 s st now)
    (addressed : Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link))
    (whole : Whole4 (wire p.val)) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) := by
  by_cases icmp : v4Protocol (wire p.val) = 1
  · let message := payload4 (wire p.val)
    by_cases checked : ChecksumVerifies message ∧ 8 ≤ message.length
    · by_cases redirect : byteAt message 0 = 5
      · exact ipNativeEvolvedAt_arrive_v4_redirect_of_lt_576 now p link atSt low ready addressed whole icmp
          checked.1 checked.2 redirect
      · by_cases echo : byteAt message 0 = 8 ∧ byteAt message 1 = 0 ∧
            (∃ e ∈ e4, e.address.val = v4Dst (wire p.val)) ∧ link ≠ .Broadcast
        · have mtu : c.mtu.val < 1280 := by
            have same : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
            rw [same]
            omega
          exact ipNativeEvolvedAt_arrive_v4_echo_of_lt_576 (plain4 := ready.plain4) now p link atSt low ready.noStale4 addressed
            echo.2.2.1 echo.2.2.2 whole icmp checked.1 checked.2 echo.1 echo.2.1
            (ipNativeEvolvedInv_owes_of_leftOwed_of_lt_1280 (plain4 := ready.plain4) atSt.inv mtu now ready.monoRoutes)
        · exact ipNativeEvolvedAt_arrive_v4_icmp_without_echo_or_redirect_of_lt_576 (plain4 := ready.plain4)
            now p link atSt low addressed whole icmp (fun _ _ => ⟨redirect, echo⟩)
    · exact ipNativeEvolvedAt_arrive_v4_icmp_without_echo_or_redirect_of_lt_576 (plain4 := ready.plain4)
        now p link atSt low addressed whole icmp (fun valid length => (checked ⟨valid, length⟩).elim)
  · exact ipNativeEvolvedAt_arrive_v4_transport_of_lt_576 (plain4 := ready.plain4) now p link atSt low addressed whole icmp

#print axioms ipNativeEvolvedAt_arrive_v4_whole_of_lt_576

end StackGlue.Poll
