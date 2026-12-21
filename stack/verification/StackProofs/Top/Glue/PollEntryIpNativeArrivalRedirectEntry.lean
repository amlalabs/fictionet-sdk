import StackProofs.Top.Glue.PollEntryIpNativeArrivalV4Redirect
import StackProofs.Top.Glue.PollEntryIpNativeArrivalV4IcmpEntry
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Owes

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Native IPv4 Redirect arrival uses the actual settlement and route update. -/
theorem ipNativeEvolvedAt_arrive_v4_redirect_of_lt_576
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
    (whole : Whole4 (wire p.val)) (icmp : v4Protocol (wire p.val) = 1)
    (valid : ChecksumVerifies (payload4 (wire p.val))) (length : 8 ≤ (payload4 (wire p.val)).length)
    (redirect : byteAt (payload4 (wire p.val)) 0 = 5) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) := by
  have mtu : c.mtu.val < 1280 := by
    have same : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
    rw [same]
    omega
  apply ipNativeEvolvedAt_arrive_v4_silent_icmp_of_lt_576 (plain4 := ready.plain4)
    (full := fun host => host.icmp.len > 0#usize) now p link atSt low addressed whole icmp _
    (ipNativeEvolvedInv_owes_of_leftOwed_of_lt_1280 (plain4 := ready.plain4) atSt.inv mtu now)
  intro sE qE inv aged redir routes header cast taken info _
  obtain ⟨host, state, pre, host', settled, run, result⟩ :=
    native_v4_deliver_redirect (plain4 := ready.plain4) inv (noStaleRoute4_entered redir routes ready.noStale4)
      (callNow now) (callNow_callNow now) aged
      link p header taken info.well_formed whole info.clean addressed info.header_len_eq info.total_len_eq
      info.source_eq info.protocol_eq (UScalar.eq_of_val_eq (info.protocol_eq.trans icmp))
      info.meaning length valid redirect cast
  refine ⟨host, state, pre, host', ?_, run, ?_⟩
  · by_cases start : sE.host.icmp.len > 0#usize
    · exact Or.inl ⟨start, settled⟩
    · have empty : pre = [] := by
        by_contra some
        have := settled.dropped some
        change ¬ 0 < sE.host.icmp.len.val at start
        omega
      obtain ⟨sameHost, sameState⟩ := settled.unchanged empty
      exact Or.inr ⟨start, sameHost, sameState, empty⟩
  rcases result with left | ⟨sg, action, paths, owed, selected, step, clock, inv, _, _⟩
  · exact Or.inl left
  · exact Or.inr ⟨sg, action, [], paths, owed, selected, step, clock, inv⟩

#print axioms ipNativeEvolvedAt_arrive_v4_redirect_of_lt_576

end StackGlue.Poll
