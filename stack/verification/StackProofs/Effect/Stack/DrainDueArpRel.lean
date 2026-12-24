import StackProofs.Effect.Stack.DrainDueArp
import StackProofs.Lemmas.LinkNotices
import IpLayer.Top.Rfc.IpRelCore

/-! # The drain with ARP work due, for related IP and link states

`drain_link_up_due_arp` for states the layers' invariants hold of: IP's
relation gives `six.len ≤ 8` (`IpLayerTop.IpRelHosts.six_len`) and the
link's invariant gives the notice limit (`upward_notices_le_of_inv`). -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackDifftest

variable {R MB : Usize}

/-- `drain_link_up_due_arp` for an IP the IP relation relates and a link its
invariant holds of. -/
theorem drain_link_up_due_arp_of_rel {U : Type} (UpperInst : Upper U) (upper : U)
    (hupper : ∀ u, ∃ u', UpperInst.unblocked u = ok u')
    (hfailed : ∀ u now token, ∃ u', UpperInst.failed_v6 u now token = ok u') (s : Stack R MB)
    (hstart : s.link.owed_up_start.val < 16)
    (hlnow : s.link.now.val < s.link.due.val)
    (hnow : s.last_now.val < s.link.due.val)
    (harp : s.link.arp_due.val ≤ s.last_now.val)
    (howed : s.link.owed_len = 0#usize)
    (hicmp : s.ip.host.icmp.len = 0#usize)
    (hreasm : s.ip.reasm.earliest = core.num.U64.MAX)
    (hwant : s.ip.host.want_wake = core.num.U64.MAX)
    {H : FictionetSpec.Ip.Host.Whole.Hosts} {c₀ : fictionet_layer_ip.Config}
    {e4 : List fictionet_layer_ip.Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : FictionetSpec.Ip.Host.Whole.State → Prop} {l : List FictionetSpec.Ip.Host.Whole.Ev}
    {h : List IpLayerTop.IpEv}
    (hip : IpLayerTop.IpRelHosts (StackEffect.stackMem R MB) H c₀ e4 g4 g6 ct s.ip l h)
    (hlink : LinkInvOf s.link) :
    ∃ s' upper', Stack.drain_link_up UpperInst s upper = ok (s', upper') ∧
      s'.link.owed_up_len = 0#usize ∧
      s'.link_due.val = min s'.link.due.val s'.link.arp_due.val ∧
      Link.Nd.Host.Variables.parameters
        ⟨s'.link.nd.link_mtu.val, s'.link.nd.cur_hop_limit.val,
         s'.link.nd.base_reachable_ms.val, s'.link.nd.reachable_ms.val,
         s'.link.nd.retrans_ms.val⟩ =
      Link.Nd.Host.Variables.parameters
        ⟨s.link.nd.link_mtu.val, s.link.nd.cur_hop_limit.val,
         s.link.nd.base_reachable_ms.val, s.link.nd.reachable_ms.val,
         s.link.nd.retrans_ms.val⟩ ∧
      s'.link.arp_due = s.link.arp_due ∧
      s'.link.now.val = max s.link.now.val s.last_now.val ∧
      (LinkEffect.deferredAt s'.link.deferred s'.link.now = false →
        Stack.next_poll_ms s' s'.last_now core.num.U64.MAX = ok (some s'.last_now)) ∧
      (LinkEffect.deferredAt s'.link.deferred s'.link.now = true →
        ∃ w, Stack.next_poll_ms s' s'.last_now core.num.U64.MAX = ok (some w) ∧
          s'.last_now.val ≤ w.val ∧ ∀ t, s'.last_now.val ≤ t → (t < w.val ↔
            t < min (s'.link.now.val + 1) (U64.max - 1) ∧
            t < (if s.ip.host.ident4_wake.val = 0 then U64.max
              else min s.ip.host.ident4_wake.val (U64.max - 1)) ∧
            (∀ route ∈ s'.ip.host.routes4.val.take s'.ip.host.routes4_len.val,
              s'.ip.host.now.val < route.expires_at.val → t < route.expires_at.val) ∧
            ∀ route ∈ s'.ip.host.routes6.val.take s'.ip.host.routes6_len.val,
              s'.ip.host.now.val < route.expires_at.val → t < route.expires_at.val)) :=
  drain_link_up_due_arp UpperInst upper hupper hfailed s hstart hlnow hnow harp howed hicmp hreasm hwant
    (IpLayerTop.IpRelHosts.six_len hip) (upward_notices_le_of_inv hlink) (router_next_lt_of_inv hlink)

end StackDifftest
