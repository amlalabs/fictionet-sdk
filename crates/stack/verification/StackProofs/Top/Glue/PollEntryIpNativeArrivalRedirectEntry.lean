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

private theorem redirect_off_entered {a b : StackHost R MB} (same : redirOf a = redirOf b)
    (off : b.redirect4_set = false) : a.redirect4_set = false := by
  unfold redirOf at same
  rw [off] at same
  by_contra on
  simp [Bool.eq_true_of_not_eq_false on] at same

/-- Native IPv4 Redirect arrival uses the actual route update. -/
theorem ipNativeEvolvedAt_arrive_v4_redirect_of_lt_576
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (low : c₀.mtu.val < 576)
    (noStale4 : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (noRedir4 : r4 = [] ∨ s.host.redirect4_set = false)
    (plain4 : c.any_ip = false ∨ r4 = [])
    (addressed : Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link))
    (whole : Whole4 (wire p.val)) (icmp : v4Protocol (wire p.val) = 1)
    (valid : ChecksumVerifies (payload4 (wire p.val))) (length : 8 ≤ (payload4 (wire p.val)).length)
    (redirect : byteAt (payload4 (wire p.val)) 0 = 5) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) := by
  have mtu : c.mtu.val < 1280 := by
    have same : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
    rw [same]
    omega
  apply ipNativeEvolvedAt_arrive_v4_silent_icmp_of_lt_576 (plain4 := plain4)
    (full := fun _ => False) now p link atSt low addressed whole _
    (ipNativeEvolvedInv_owes_of_leftOwed_of_lt_1280 (plain4 := plain4) atSt.inv mtu now)
  intro sE qE inv _ redir routes header cast taken info _
  obtain ⟨host', sg, action, paths, owed, run, selected, step, clock, inv, _, _⟩ :=
    native_v4_deliver_redirect (plain4 := plain4) inv (noStaleRoute4_entered redir routes noStale4)
      (noRedir4.imp id fun off => .inr (redirect_off_entered redir off))
      (callNow now) (callNow_callNow now)
      link p header taken info.well_formed whole info.clean addressed info.header_len_eq info.total_len_eq
      info.source_eq info.protocol_eq (UScalar.eq_of_val_eq (info.protocol_eq.trans icmp))
      info.meaning length valid redirect cast
  exact ⟨sE.host, qE, [], host', Or.inr ⟨id, rfl, rfl, rfl⟩, run,
    Or.inr ⟨sg, action, [], paths, owed, selected, step, clock, inv⟩⟩

#print axioms ipNativeEvolvedAt_arrive_v4_redirect_of_lt_576

end StackGlue.Poll
