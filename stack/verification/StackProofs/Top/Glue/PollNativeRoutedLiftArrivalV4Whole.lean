import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4TransportFull
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4IcmpFull
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4Echo

/-! Exhaustive routed native arrival for an addressed whole IPv4 packet. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- For an addressed whole IPv4 packet, native arrival and its full routed
observation are established for every parser and protocol branch. -/
theorem ipNativeRoutedAt_arrive_v4_whole_addressed
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (clock : s.host.now.val ≤ callTime now)
    (whole : Whole4 (wire p.val)) (addressed : Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link)) :
    IpNativeRoutedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) := by
  classical
  by_cases icmp : v4Protocol (wire p.val) = 1
  · by_cases redirect : ChecksumVerifies (payload4 (wire p.val)) ∧
        8 ≤ (payload4 (wire p.val)).length ∧ byteAt (payload4 (wire p.val)) 0 = 5
    · exact ipNativeRoutedAt_arrive_v4_redirect now p link atSt noStale clock addressed whole icmp
        redirect.1 redirect.2.1 redirect.2.2
    · by_cases echo : ChecksumVerifies (payload4 (wire p.val)) ∧ 8 ≤ (payload4 (wire p.val)).length ∧
          byteAt (payload4 (wire p.val)) 0 = 8 ∧ byteAt (payload4 (wire p.val)) 1 = 0 ∧
            (∃ e ∈ e4, e.address.val = v4Dst (wire p.val)) ∧ link ≠ .Broadcast
      · obtain ⟨checksum, length, kind, code, localDest, unicast⟩ := echo
        exact ipNativeRoutedAt_arrive_v4_echo now p link atSt noStale clock addressed localDest unicast
          whole icmp checksum length kind code
      · apply ipNativeRoutedAt_arrive_v4_icmp_without_echo_or_redirect now p link atSt addressed whole icmp
        intro checksum length
        exact ⟨fun kind => redirect ⟨checksum, length, kind⟩,
          fun ordinary => echo ⟨checksum, length, ordinary⟩⟩
  · exact ipNativeRoutedAt_arrive_v4_transport now p link atSt addressed whole icmp

/-- A whole IPv4 packet also admits the ordinary native unaddressed drop
when IPv4 acquisition is inactive. -/
theorem ipNativeRoutedAt_arrive_v4_whole
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (clock : s.host.now.val ≤ callTime now)
    (whole : Whole4 (wire p.val))
    (ready : Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link) ∨ s.host.acquiring4 = .No) :
    IpNativeRoutedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) := by
  classical
  by_cases addressed : Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link)
  · exact ipNativeRoutedAt_arrive_v4_whole_addressed now p link atSt noStale clock whole addressed
  · exact ipNativeRoutedAt_arrive_v4_unaddressed now p link atSt (ready.resolve_left addressed) addressed

end StackGlue.Poll
