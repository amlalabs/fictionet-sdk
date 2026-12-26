import StackProofs.Top.Glue.PollEntryIpNativeArrivalV4Echo
import StackProofs.Top.Glue.PollEntryIpNativeArrivalV4IcmpEntry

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

/-- The native IPv4 Echo arrival replays settlement before receive. If a response
remains pending, the caller supplies the prepare or unblocked-prepare witness. -/
theorem ipNativeEvolvedAt_arrive_v4_echo_of_lt_576
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (low : c₀.mtu.val < 576)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (addressed : Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link))
    (localDest : ∃ e ∈ e4, e.address.val = v4Dst (wire p.val))
    (unicast : link ≠ .Broadcast)
    (whole : Whole4 (wire p.val)) (icmp : v4Protocol (wire p.val) = 1)
    (valid : ChecksumVerifies (payload4 (wire p.val))) (length : 8 ≤ (payload4 (wire p.val)).length)
    (echo : byteAt (payload4 (wire p.val)) 0 = 8)
    (waiting : LeftOwed (ipMem R MB) s.host (callNow now) →
      OwesPrepare (ipTakes R MB) s now ∨ HeldBack (ipTakes R MB) s now)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) := by
  apply ipNativeEvolvedAt_arrive_v4_silent_icmp_of_lt_576 (plain4 := plain4)
    (full := fun host => host.icmp.len >= host.icmp.count) now p link atSt low addressed whole _ waiting
  intro sE qE inv aged redir routes header cast taken info ours
  have localHeader : IsLocal4 e4 header.destination := by unfold IsLocal4; rw [info.destination_eq]; exact localDest
  rw [ours localHeader unicast]
  obtain ⟨host, state, pre, host', settled, run, result⟩ :=
    native_v4_deliver_echo inv (noStaleRoute4_entered redir routes noStale) (callNow now) (callNow_callNow now) aged
      link p header taken info.well_formed whole info.clean addressed localHeader info.header_len_eq
      info.total_len_eq info.source_eq info.destination_eq info.protocol_eq
      (UScalar.eq_of_val_eq (info.protocol_eq.trans icmp)) info.meaning length valid echo
  refine ⟨host, state, pre, host', settled.imp (fun known => ⟨known.1, known.2⟩)
    (fun known => ⟨Nat.not_le.mpr known.1, known.2⟩), run, ?_⟩
  rcases result with left | ⟨sg, action, owe, selected, step, clock, inv⟩
  · refine Or.inl ⟨left.1, left.2, whole, icmp, length, valid, echo, ?_⟩
    have long : 20 ≤ (wire p.val).length := info.well_formed.1
    rw [← IpLayerWireFacts.destination4_natBytes (wire p.val) (by omega) header.destination info.destination_eq, local4_hostOf_iff]
    exact localHeader
  · exact Or.inr ⟨sg, action, owe, state.paths, state.owed ++ owe, selected, step, clock, inv⟩

#print axioms ipNativeEvolvedAt_arrive_v4_echo_of_lt_576

end StackGlue.Poll
