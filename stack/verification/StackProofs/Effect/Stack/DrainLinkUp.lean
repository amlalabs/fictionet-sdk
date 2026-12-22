import FictionetStack.Groups.Upper
import FictionetStack.Groups.Stack_poll_maintenance
import FictionetStack.Groups.deliver_link_up_notice
import FictionetStack.Groups.next_config_gen
import FictionetStack
import LinkLayer.Effect.DeferredNow
import LinkLayer.Effect.WakeDeferred
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.U64
import IpLayer.Effect.Ip.Wake
import IpLayer.Step.DropTo
import IpLayer.Step.Send
import StackProofs.Lemmas.EffectSupport
import StackProofs.Effect.Ingress.DeliverLinkUpNotice
import StackProofs.Effect.Stack.DrainLinkUpLoop
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Effect.Stack.LowerWake
import StackProofs.Effect.Stack.NextPollMs
import StackProofs.Effect.Stack.ClampedNow
import StackProofs.Effect.Stack.DrainNotice
import StackProofs.Effect.Stack.DrainPull
import IpLayer.Top.Rfc.IpRelCore
import StackProofs.Lemmas.LinkNotices
import StackProofs.Effect.Stack.DrainNoticeKinds
import FictionetStack.Groups.Stack_drain_link_up_loop
import FictionetStack.Groups.Stack_pull

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackDifftest

variable {R MB : Usize}

/-- A step that keeps IP's host and reassembly keeps its invariant. -/
private theorem ipInv_of_host_reasm {ip ip' : StackIp R MB} {c : fictionet_layer_ip.Config}
    {e4 : List fictionet_layer_ip.Cidr4} {e6 : List fictionet_layer_ip.Cidr6} {g4 : List U32}
    {g6 : List U128} {q : FictionetSpec.Ip.Host.Whole.State}
    (inv : IpLayerSend.IpInv (StackEffect.stackMem R MB) c e4 e6 g4 g6 ip q)
    (host : ip'.host = ip.host) (reasm : ip'.reasm = ip.reasm) :
    IpLayerSend.IpInv (StackEffect.stackMem R MB) c e4 e6 g4 g6 ip' q := by
  rcases ip with ⟨h, r, d, t, f⟩
  rcases ip' with ⟨h', r', d', t', f'⟩
  simp only at host reasm
  subst host reasm
  exact ⟨{ inv.toIpInv0 with pmax := inv.pmax.frame rfl rfl rfl }, inv.holdNone⟩

open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerWire in
/-- The actual next queued unreachable notice advances the native drain
and filters that next hop from the ordered IP FIFO. The pull pops the
notice and, from a ring at the ordinary limit with the router untold,
queues the router report again (`retried l`).
Restated from `l2.owed_up_len.val = n ∧ l2.owed_up = l.owed_up ∧ l2.nd = l.nd`, with the new
premise `upward_notices ≤ 32`: the retry changes the ring and `router_told` (native test
`a_full_notice_queue_does_not_hide_router_expiry`); without the premise the retry writes past
the 32-place ring and the pull fails (`pull_owed_up_before_due_with_order`). -/
theorem drain_link_up_unreachable_before_due {U : Type} (UpperInst : Upper U)
    (l : LinkLayerState.ArrayLink) (ip : StackIp R MB) (upper informed upper1 : U) (now : U64) (n : Nat) (hop : U128) (token : U64)
    {c : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4} {e6 : List fictionet_layer_ip.Cidr6}
    {g4 : List U32} {g6 : List U128} {q : Whole.State}
    (hinv : IpLayerSend.IpInv (StackEffect.stackMem R MB) c e4 e6 g4 g6 ip q)
    (hlen : l.owed_up_len.val = n + 1) (hstart : l.owed_up_start.val < 32)
    (hlnow : l.now.val < l.due.val) (hnow : now.val < l.due.val)
    (harp : max now.val l.now.val < l.arp_due.val)
    (hhead : Std.Array.index_usize l.owed_up l.owed_up_start = ok (.Unreachable hop token))
    (handed : (if token = 0#u64 then ok upper else UpperInst.failed_v6 upper now token) = ok informed)
    (told : UpperInst.unblocked informed = ok upper1) (hnotices : l.upward_notices.val ≤ 32) (hnext : l.nd.router_next.val < 2) :
    let keep := IpLayerDropTo.Keep (.V6 (core.num.U128.to_be_bytes hop))
    ∃ l2 ip2, Stack.drain_link_up_loop UpperInst l ip upper now false =
        Stack.drain_link_up_loop UpperInst l2 ip2 upper1 now false ∧
      l2.owed_up_len.val = n + (retried l).length ∧ l2.owed_up_start.val < 32 ∧
      (retried l = [] → l2.owed_up = l.owed_up) ∧
      l2.now.val < l2.due.val ∧ l2.due = l.due ∧ l2.arp_due = l.arp_due ∧
      l2.nd = { l.nd with router_told := l2.nd.router_told } ∧
      l2.owed_len = l.owed_len ∧ l2.owed = l.owed ∧ l2.owed_start = l.owed_start ∧
      ip2.host.now = ip.host.now ∧
      IpLayerSend.IpInv (StackEffect.stackMem R MB) c e4 e6 g4 g6 ip2 { q with owed := q.owed.filter keep } ∧
      (∀ entry rest, q.owed = entry :: rest → keep entry = true →
        q.owed.filter keep = entry :: rest.filter keep) ∧
      LinkLayerState.ringElems l.owed_up.val l.owed_up_start.val (n + 1) 32 ++ retried l =
        .Unreachable hop token :: LinkLayerState.ringElems l2.owed_up.val l2.owed_up_start.val l2.owed_up_len.val 32 ∧
      untoldRouter l2 + (retried l).length = untoldRouter l := by
  intro keep
  obtain ⟨item, l2, hitem, hpull, hup, hst, hlen2, hclock, _, holen, ho, host, hdue, harp, hnd, hring, -, -,
      huntold⟩ :=
    pull_owed_up_before_due_with_order l now n hlen hstart hlnow hnow harp hnotices hnext
  rw [hhead] at hitem
  have he : item = .Unreachable hop token := (Result.ok_injective hitem).symm
  subst item
  obtain ⟨delivered, hdelivery, hipclock, hinv2, hsurvives⟩ :=
    deliver_link_up_notice_unreachable_filter ip now
      { next_hop := .V6 (core.num.U128.to_be_bytes hop),
        resolution := token, packet := fictionet_layer_link.EMPTY_PACKET.to_slice } hinv
  let ip2 := { delivered with failed_v6 := 0#u64 }
  let failure := if token = 0#u64 then none else some token
  have slot : delivered.failed_v6 = token := deliver_unreachable_v6_slot ip now hop token _ hdelivery
  have read : StackEffect.takeResolutionFailure delivered = ok (failure, ip2) := by
    simpa only [slot] using read_notice_failure delivered
  have report : (match (generalizing := false) failure with
      | none => ok upper
      | some resolution => UpperInst.failed_v6 upper now resolution) = ok informed := by
    by_cases empty : token = 0#u64 <;> simpa [failure, empty] using handed
  have step := StackEffect.drain_link_up_loop_step_up_notice UpperInst l l2 ip delivered ip2
    upper informed upper1 now failure _ hpull hdelivery read report told
  exact ⟨l2, ip2, step, hlen2, hst, hup, hclock, hdue, harp, hnd, holen, ho, host,
    hipclock, ipInv_of_host_reasm hinv2 rfl rfl, hsurvives, hring, huntold⟩

open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerWire in
/-- A one-notice drain completes with the actual ordered next-hop filter;
or, when the pop retries the router report (`retried l`, the ring at an
ordinary limit of one with the router untold), it goes on with a link that
owes exactly that report.
Restated from `Stack.drain_link_up_loop … = ok (l2, ip2, upper1) ∧ l2.owed_up_len = 0#usize ∧
l2.owed_up = l.owed_up ∧ l2.nd = l.nd`, with the new premise `upward_notices ≤ 32`: with
`upward_notices = 1`, Ethernet and an untold router, the pull that hands the notice up queues
the router report (native test `a_full_notice_queue_does_not_hide_router_expiry`, the same
setting: one upward notice), so the drain has a second notice to hand up and `router_told`
changes. -/
theorem drain_link_up_single_unreachable {U : Type} (UpperInst : Upper U)
    (l : LinkLayerState.ArrayLink) (ip : StackIp R MB) (upper informed upper1 : U) (now : U64) (hop : U128) (token : U64)
    {c : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4} {e6 : List fictionet_layer_ip.Cidr6}
    {g4 : List U32} {g6 : List U128} {q : Whole.State}
    (hinv : IpLayerSend.IpInv (StackEffect.stackMem R MB) c e4 e6 g4 g6 ip q)
    (hlen : l.owed_up_len.val = 1) (hstart : l.owed_up_start.val < 32)
    (hlnow : l.now.val < l.due.val) (hnow : now.val < l.due.val)
    (harp : max now.val l.now.val < l.arp_due.val)
    (hhead : Std.Array.index_usize l.owed_up l.owed_up_start = ok (.Unreachable hop token))
    (handed : (if token = 0#u64 then ok upper else UpperInst.failed_v6 upper now token) = ok informed)
    (told : UpperInst.unblocked informed = ok upper1) (hnotices : l.upward_notices.val ≤ 32) (hnext : l.nd.router_next.val < 2) :
    let keep := IpLayerDropTo.Keep (.V6 (core.num.U128.to_be_bytes hop))
    ∃ l2 ip2,
      (retried l = [] → Stack.drain_link_up_loop UpperInst l ip upper now false = ok (l2, ip2, upper1)) ∧
      (retried l ≠ [] → Stack.drain_link_up_loop UpperInst l ip upper now false =
        Stack.drain_link_up_loop UpperInst l2 ip2 upper1 now false) ∧
      l2.owed_up_len.val = (retried l).length ∧
      LinkLayerState.ringElems l2.owed_up.val l2.owed_up_start.val l2.owed_up_len.val 32 = retried l ∧
      l2.owed_up_start.val < 32 ∧ (retried l = [] → l2.owed_up = l.owed_up) ∧
      l2.now.val < l2.due.val ∧ l2.due = l.due ∧ l2.arp_due = l.arp_due ∧
      l2.nd = { l.nd with router_told := l2.nd.router_told } ∧
      l2.owed_len = l.owed_len ∧ l2.owed = l.owed ∧ l2.owed_start = l.owed_start ∧
      ip2.host.now = ip.host.now ∧
      IpLayerSend.IpInv (StackEffect.stackMem R MB) c e4 e6 g4 g6 ip2 { q with owed := q.owed.filter keep } ∧
      (∀ entry rest, q.owed = entry :: rest → keep entry = true →
        q.owed.filter keep = entry :: rest.filter keep) := by
  intro keep
  obtain ⟨l2, ip2, hstep, hlen2, hst, hup, hclock, hdue, harp2, hnd,
    holen, ho, host, hipclock, hinv2, hsurvives, hring, -⟩ :=
      drain_link_up_unreachable_before_due UpperInst l ip upper informed upper1 now 0 hop token hinv hlen hstart hlnow hnow harp
        hhead handed told hnotices hnext
  have ring : LinkLayerState.ringElems l2.owed_up.val l2.owed_up_start.val l2.owed_up_len.val 32 = retried l := by
    have one : LinkLayerState.ringElems l.owed_up.val l.owed_up_start.val (0 + 1) 32 = [.Unreachable hop token] := by
      rw [LinkLayerState.ringElems_pop _ _ 0 32 (by decide), LinkLayerState.ringElems_zero, Nat.mod_eq_of_lt hstart]
      have entries : l.owed_up.val.length = 32 := l.owed_up.property
      obtain ⟨item, read, value⟩ := ok_of_spec
        (Std.Array.index_usize_spec l.owed_up l.owed_up_start (by simpa [entries] using hstart))
      rw [hhead, ok.injEq] at read
      subst read
      rw [value]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [entries]; exact hstart)]
    rw [one, List.singleton_append, List.cons.injEq] at hring
    exact hring.2.symm
  refine ⟨l2, ip2, ?_, fun _ => hstep, by rw [hlen2]; simp, ring, hst, hup, hclock, hdue, harp2, hnd,
    holen, ho, host, hipclock, hinv2, hsurvives⟩
  intro none
  have hzero : l2.owed_up_len = 0#usize := by
    apply UScalar.eq_of_val_eq
    rw [hlen2, none]
    rfl
  rw [hstep, drain_link_up_empty_before_due UpperInst l2 ip2 upper1 now hzero (by rw [hdue]; exact hnow)
    (by rw [harp2]; omega)]

open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerWire in
private theorem deliver_queued_link_notice_filter
    (ip : StackIp R MB) (now : U64) (item : fictionet_layer_link.OwedUp)
    {c : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {e6 : List fictionet_layer_ip.Cidr6} {g4 : List U32} {g6 : List U128} {q : Whole.State}
    (hinv : IpLayerSend.IpInv (StackEffect.stackMem R MB) c e4 e6 g4 g6 ip q)
    (keeps : KeepsSix ip.host.six.router item) :
    ∃ ip', deliver_link_up_notice ip now (LinkLayerState.queuedNotice item) = ok (true, ip') ∧
      ip'.host.now = ip.host.now ∧ ip'.host.six = ip.host.six ∧
      IpLayerSend.IpInv (StackEffect.stackMem R MB) c e4 e6 g4 g6 ip'
        { q with
          owed := q.owed.filter (keepQueuedNotice item)
          linkMtu6 := queuedLinkMtu c.mtu.val q.linkMtu6 item } := by
  cases item with
  | Address r => exact keeps.elim
  | Parameters params =>
    have same : params.router = ip.host.six.router := keeps
    obtain ⟨host, q', run, clock, step, inv⟩ := IpLayerSend.link_parameters_inv _ c e4 e6 g4 g6 ip q hinv params
    obtain ⟨host2, run2, -, -, -, six2⟩ := link_parameters_frame ip.host params
    have hh : host2 = host := by
      rw [run] at run2
      exact (Library.ok_inj run2).symm
    subst hh
    have observed : q' = { q with linkMtu6 := queuedLinkMtu c.mtu.val q.linkMtu6 (.Parameters params) } := by
      simpa only [Whole.Step, IpLayerHost.hostOf_mtu6, queuedLinkMtu] using step
    obtain ⟨ip2, run3, host3, reasm3⟩ := lower_progress_frame { ip with host := host2 }
    have hr : params.router = ({ ip with host := host2 } : StackIp R MB).host.six.router := by
      change params.router = host2.six.router
      rw [six2]
      exact same
    refine ⟨ip2, ?_, by rw [host3]; exact clock, by rw [host3]; exact six2, ?_⟩
    · change deliver_link_up_notice ip now (.Parameters params) = _
      rw [deliver_parameters_eq, run2, bind_ok, hr, router6_same, bind_ok, run3, bind_ok]
    · rw [observed] at inv
      simpa only [keepQueuedNotice, List.filter_true] using ipInv_of_host_reasm inv host3 reasm3
  | Unreachable hop token =>
    obtain ⟨ip1, run1, clock1, inv1⟩ := IpLayerDropTo.unreachable_spec _ c e4 e6 g4 g6 ip q hinv
      (.V6 (core.num.U128.to_be_bytes hop)) token
    obtain ⟨ip2, run2, host2, reasm2⟩ := lower_progress_frame ip1
    refine ⟨ip2, ?_, by rw [host2]; exact clock1, by rw [host2]; exact unreachable_six ip ip1 _ _ run1,
      ipInv_of_host_reasm inv1 host2 reasm2⟩
    change deliver_link_up_notice ip now (.Unreachable _) = _
    rw [deliver_unreachable_eq]
    exact (by rw [run1, bind_ok, run2, bind_ok])
  | Unreachable4 hop =>
    obtain ⟨ip1, run1, clock1, inv1⟩ := IpLayerDropTo.unreachable_spec _ c e4 e6 g4 g6 ip q hinv
      (.V4 (core.num.U32.to_be_bytes hop)) 0#u64
    obtain ⟨ip2, run2, host2, reasm2⟩ := lower_progress_frame ip1
    refine ⟨ip2, ?_, by rw [host2]; exact clock1, by rw [host2]; exact unreachable_six ip ip1 _ _ run1,
      ipInv_of_host_reasm inv1 host2 reasm2⟩
    change deliver_link_up_notice ip now (.Unreachable _) = _
    rw [deliver_unreachable_eq]
    exact (by rw [run1, bind_ok, run2, bind_ok])

/-! ## `drain_link_up_filter_before_due`: restated over IP's relation

The old statement held IP's invariant `IpInv` at a fixed configuration `c`
and IPv6 addresses `e6`. On the current code IP answers a queued address
report with `Ip.address6` and a parameter notice with `Ip.router6`, and both
may run `Ip.apply6`, which rewrites IP's IPv6 addresses and gateway, so no
fixed-configuration invariant holds across the drain.
`drain_link_up_rel` (`StackProofs/Effect/Stack/DrainRel.lean`) proves the
drain over IP's relation `IpLayerTop.IpRelHosts`, whose configuration evolves
with the notices: the loop returns, owes nothing up, keeps the link's owed
frames, `due`, `arp_due` and ND state and IP's clock, and IP after the drain
is related to the RFC run grown by the events of the queued notices in queue
order (`NoticeLog`).

`drain_link_up_rel_exact` (`DrainRelExact.lean`) restores the old
conclusions over the RFC state the relation names, from IP's exact notice
theorems (`IpLayerTop.notice_unreachable_done`,
`notice_parameters_same_done`), when every notice the drain hands IP keeps
IP's IPv6 addresses and router (`KeepsSix`): the RFC state's owed messages
filtered by the unreachable notices' next hops, its IPv6 link MTU from the
parameter notices, IP's answer `Done` with each notice handed below, and the
one RFC event each notice names (`ExactLog`).

`drain_link_up_rel_exact_all` (`DrainRelExactAll.lean`) covers every queued
notice exactly, address reports and parameters naming a new router included,
from IP's exact theorems (`IpLayerTop.notice_address_done`,
`notice_parameters_new_done`): each step reaches exactly the IP state,
configuration, IPv6 addresses and RFC state the theorem names
(`NoticeSpec`, `ExactChain`), the reconfiguring ones holding the addresses
the link reported unique, dropping the IPv6 route cache and revalidating the
owed messages against the new addresses and gateway. -/

private theorem drain_link_up_loop_spec {U : Type} (UpperInst : Upper U)
    (hupper : ∀ u, ∃ u', UpperInst.unblocked u = ok u')
    (hfailed : ∀ u now token, ∃ u', UpperInst.failed_v6 u now token = ok u') :
    ∀ (n : Nat) (l : LinkLayerState.ArrayLink) (ip : StackIp R MB) (upper : U) (now : U64),
      ip.host.icmp.len = 0#usize → pendingLinkDrain l = n → l.owed_up_start.val < 32 →
      l.now.val < l.due.val → now.val < l.due.val →
      ip.host.six.len.val ≤ 8 → now.val < l.arp_due.val → l.upward_notices.val ≤ 32 → l.nd.router_next.val < 2 →
      ∃ l' ip' upper', Stack.drain_link_up_loop UpperInst l ip upper now false = ok (l', ip', upper') ∧
        l'.owed_up_len = 0#usize ∧ l'.owed_len = l.owed_len ∧ l'.owed = l.owed ∧
        l'.owed_start = l.owed_start ∧ l'.due = l.due ∧ l'.arp_due = l.arp_due ∧
        l'.nd = { l.nd with router_told := l'.nd.router_told } ∧
        ip'.reasm = ip.reasm ∧ ip'.host.icmp.len = 0#usize ∧ ip'.host.want_wake = ip.host.want_wake ∧
        ip'.host.ident4_wake = ip.host.ident4_wake ∧ l'.now.val < l'.due.val := by
  intro n l ip upper now empty count hstart hlnow hnow six _ notices next
  obtain ⟨l', ip', upper', run, noUp, lo, frames, start, due, arp, nd, reasm, icmp, wake, ident, clock, -, -⟩ :=
    drain_link_up_loop_quiet UpperInst hupper hfailed n l ip upper now empty count hstart hlnow hnow six notices next
  exact ⟨l', ip', upper', run, noUp, lo, frames, start, due, arp, nd, reasm, icmp, wake, ident, clock⟩

/-- Draining `Link`'s `owed_up` queue empties `owed_up_len`, refreshes
    `link_due = min(link.due, link.arp_due)`, preserves the host's RFC 4861
    §6.3.2 link parameters (`Link.Nd.Host.Variables.parameters`), and leaves
    `Stack.next_poll_ms` after `last_now` exactly when the independent IPv4
    identification wake is after `last_now`, if a poll is scheduled. The
    upper layer is told after each notice, and its `unblocked` answers. 
`six.len ≤ 8` is stated over the translated state, as the acceptance check
requires; IP's relation proves it of every related state
(`IpLayerTop.IpRelHosts.six_len`), so `drain_link_up_quiescent_of_rel` states
this theorem without it. IP walks its eight IPv6 slots up to `six.len` on an
address report.
The ARP premise is needed: with the ARP timer due and nothing else owed,
the drain leaves the timer due and the stack polls at once (native run
2026-12-13 on the current code: all other premises held, IP's
identification wake idle, `arp_due = 0`, `last_now = 5`; `next_poll_ms`
answered 5); due ARP work is covered by `drain_link_up_due_arp`.
The premise `upward_notices ≤ 32` (the ordinary notice limit fits the link's
32-place ring, as `Link::new` requires) is new: a pull from a ring at the
ordinary limit with an untold router retries the router report
(`Link::pull_owed`), and past the ring that write fails, so without it the
drain fails (Lean check: link owed_up_len = upward_notices = 49,
owed_up_start = 15, Ethernet, untold router, neither timer due). -/
theorem drain_link_up_quiescent_rfc {U : Type} (UpperInst : Upper U) (upper : U)
    (hupper : ∀ u, ∃ u', UpperInst.unblocked u = ok u')
    (hfailed : ∀ u now token, ∃ u', UpperInst.failed_v6 u now token = ok u') (s : Stack R MB)
    (hstart : s.link.owed_up_start.val < 16)
    (hlnow : s.link.now.val < s.link.due.val)
    (hnow : s.last_now.val < s.link.due.val)
    (harp : s.last_now.val < s.link.arp_due.val)
    (howed : s.link.owed_len = 0#usize)
    (hicmp : s.ip.host.icmp.len = 0#usize)
    (hreasm : s.ip.reasm.earliest = core.num.U64.MAX)
    (hwant : s.ip.host.want_wake = core.num.U64.MAX)
    (hsix : s.ip.host.six.len.val ≤ 8)
    (hnotices : s.link.upward_notices.val ≤ 32)
    (hnext : s.link.nd.router_next.val < 2) :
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
      (∀ w, Stack.next_poll_ms s' s'.last_now core.num.U64.MAX = ok (some w) →
        (s'.last_now.val < w.val ↔
          s'.last_now.val < (if s.ip.host.ident4_wake.val = 0 then U64.max
            else min s.ip.host.ident4_wake.val (U64.max - 1)))) := by
  obtain ⟨l', ip', upper', hl', hup0, holen, _, _, hdue, harp_eq, hnd_eq, reasm, ipQuiet, want, ident, lnow⟩ :=
    drain_link_up_loop_spec UpperInst hupper hfailed (pendingLinkDrain s.link) s.link s.ip upper s.last_now
      hicmp rfl (by omega) hlnow hnow hsix harp hnotices hnext
  let ld := if l'.due < l'.arp_due then l'.due else l'.arp_due
  let s' : Stack R MB := { s with link := l', ip := ip', link_due := ld }
  have hsync : Stack.sync_link_due { s with link := l', ip := ip' } = ok s' := by
    rw [StackEffect.sync_link_due_eq]
    by_cases hlt : l'.due < l'.arp_due <;> simp [s', ld, hlt]
  have hld_val : s'.link_due.val = min s'.link.due.val s'.link.arp_due.val := by
    dsimp [s', ld]
    by_cases hlt : l'.due < l'.arp_due
    · have : l'.due.val < l'.arp_due.val := hlt
      simp [hlt]; omega
    · have : ¬ (l'.due.val < l'.arp_due.val) := hlt
      simp [hlt]; omega
  have hdrain : Stack.drain_link_up UpperInst s upper = ok (s', upper') := by
    unfold Stack.drain_link_up
    rw [hl']
    simp only [Std.bind_ok, Std.uncurry_apply_pair, hsync]
  -- The link's wake: its first timer, or after a deferral at its time the
  -- next time; either way after the stack's clock.
  obtain ⟨lw, hlw, hlw_gt⟩ : ∃ lw : U64,
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        s'.link = ok lw ∧ s'.last_now.val < lw.val := by
    have hlo0 : s'.link.owed_len = 0#usize := by dsimp [s']; rw [holen]; exact howed
    have hup0' : s'.link.owed_up_len = 0#usize := hup0
    have hnowlt : s'.link.now.val < s'.link.due.val := lnow
    have hduemax : s'.link.due.val ≤ U64.max := by scalar_tac
    have hlast_arp : s'.last_now.val < s'.link.arp_due.val := by
      show s.last_now.val < l'.arp_due.val
      rw [harp_eq]; exact harp
    have hlast_due : s'.last_now.val < s'.link.due.val := by
      show s.last_now.val < l'.due.val
      rw [hdue]; exact hnow
    obtain ⟨wd, hwd, hrun⟩ := LinkEffect.wake_deferred_effect fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32 s'.link
    have hnoup : ¬ s'.link.owed_up_len > 0#usize := by rw [hup0']; decide
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
    simp only [hup0', hlo0, show ¬ (0#usize > 0#usize) by decide,
      decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, LinkEffect.deferred_now_eq,
      Std.bind_ok]
    by_cases hlt : s'.link.arp_due < s'.link.due
    · simp only [hlt, ↓reduceIte, Std.bind_ok]
      by_cases hle : s'.link.arp_due ≤ s'.link.now
      · have hlev : s'.link.arp_due.val ≤ s'.link.now.val := hle
        by_cases hd : LinkEffect.deferredAt s'.link.deferred s'.link.now = true
        · simp only [hle, hd, ↓reduceIte, hwd]
          refine ⟨wd, rfl, ?_⟩
          cases hrun with
          | up h => exact absurd h hnoup
          | next _ _ hwv => omega
          | timer _ hno => exact absurd (Or.inr (Or.inl hle)) hno
        · simp only [hle, hd, Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, rfl, hlast_arp⟩
      · simp only [hle, ↓reduceIte]
        exact ⟨_, rfl, hlast_arp⟩
    · simp only [hlt, ↓reduceIte, Std.bind_ok]
      by_cases hle : s'.link.due ≤ s'.link.now
      · have hlev : s'.link.due.val ≤ s'.link.now.val := hle
        omega
      · simp only [hle, ↓reduceIte]
        exact ⟨_, rfl, hlast_due⟩
  -- With no ICMP message owed, IP's wake is its three clocks.
  have empty : s'.ip.host.icmp.len.val = 0 := congrArg UScalar.val ipQuiet
  obtain ⟨iw, iwRun, heq⟩ := IpEffect.ip_wake_quiet (StackEffect.stackMem R MB) s'.ip empty
  have iwVal : iw.val = IpEffect.identificationWake s.ip.host.ident4_wake := by
    have iwBound : IpEffect.identificationWake s.ip.host.ident4_wake ≤ U64.max := by
      simp only [IpEffect.identificationWake]
      split <;> omega
    have hmax := LinkLayerState.u64_max_val
    change iw.val = min (IpEffect.identificationWake ip'.host.ident4_wake)
      (min ip'.host.want_wake.val ip'.reasm.earliest.val) at heq
    rw [ident, want, reasm, hwant, hreasm, hmax, Nat.min_self, Nat.min_eq_left iwBound] at heq
    exact heq
  let lower : U64 := if lw < iw then lw else iw
  have lowerVal : lower.val = min lw.val iw.val := by
    dsimp only [lower]
    split <;> scalar_tac
  have hlower : Stack.lower_wake s' = ok lower := by
    rw [StackEffect.lower_wake_eq, hlw, Std.bind_ok, iwRun, Std.bind_ok]
    dsimp only [lower]
    by_cases hlt : lw < iw <;> simp [hlt]
  have lowerMinMax : (if lower < core.num.U64.MAX then ok lower else ok core.num.U64.MAX) =
      (ok lower : Result U64) := by
    by_cases hlt : lower < core.num.U64.MAX
    · simp [hlt]
    · have hle := u64_le_max lower
      have hmax : lower = core.num.U64.MAX := UScalar.eq_of_val_eq (by
        have hnot : ¬ (lower.val < core.num.U64.MAX.val) := hlt
        omega)
      simp [hmax]
  have hparams :
      Link.Nd.Host.Variables.parameters
        ⟨s'.link.nd.link_mtu.val, s'.link.nd.cur_hop_limit.val,
         s'.link.nd.base_reachable_ms.val, s'.link.nd.reachable_ms.val,
         s'.link.nd.retrans_ms.val⟩ =
      Link.Nd.Host.Variables.parameters
        ⟨s.link.nd.link_mtu.val, s.link.nd.cur_hop_limit.val,
         s.link.nd.base_reachable_ms.val, s.link.nd.reachable_ms.val,
         s.link.nd.retrans_ms.val⟩ := by
    dsimp [s']
    rw [hnd_eq]
  refine ⟨s', upper', hdrain, hup0, hld_val, hparams, ?_⟩
  intro w hnext
  rw [StackEffect.next_poll_ms_eq, StackEffect.clamped_now_eq, StackEffect.clampedNow, ite_self] at hnext
  simp only [Std.bind_ok, hlower] at hnext
  rw [lowerMinMax] at hnext
  simp only [Std.bind_ok] at hnext
  change s'.last_now.val < w.val ↔
    s'.last_now.val < IpEffect.identificationWake s.ip.host.ident4_wake
  rw [← iwVal]
  by_cases hmax : lower = core.num.U64.MAX
  · simp [hmax] at hnext
  · by_cases elapsed : lower < s'.last_now
    · simp only [hmax, elapsed, ↓reduceIte, ok.injEq, Option.some.injEq] at hnext
      have early : lower.val < s'.last_now.val := elapsed
      rw [← hnext]
      omega
    · simp only [hmax, elapsed, ↓reduceIte, ok.injEq, Option.some.injEq] at hnext
      rw [← hnext]
      omega


/-- `drain_link_up_quiescent_rfc` for an IP the IP relation relates: the
relation gives IP's bound on its IPv6 addresses. 
The link's invariant gives the notice limit (`upward_notices_le_of_inv`). -/
theorem drain_link_up_quiescent_of_rel {U : Type} (UpperInst : Upper U) (upper : U)
    (hupper : ∀ u, ∃ u', UpperInst.unblocked u = ok u')
    (hfailed : ∀ u now token, ∃ u', UpperInst.failed_v6 u now token = ok u') (s : Stack R MB)
    (hstart : s.link.owed_up_start.val < 16)
    (hlnow : s.link.now.val < s.link.due.val)
    (hnow : s.last_now.val < s.link.due.val)
    (harp : s.last_now.val < s.link.arp_due.val)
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
      (∀ w, Stack.next_poll_ms s' s'.last_now core.num.U64.MAX = ok (some w) →
        (s'.last_now.val < w.val ↔
          s'.last_now.val < (if s.ip.host.ident4_wake.val = 0 then U64.max
            else min s.ip.host.ident4_wake.val (U64.max - 1)))) :=
  drain_link_up_quiescent_rfc UpperInst upper hupper hfailed s hstart hlnow hnow harp howed hicmp hreasm hwant
    (IpLayerTop.IpRelHosts.six_len hip) (upward_notices_le_of_inv hlink)
    (router_next_lt_of_inv hlink)
end StackDifftest

open Aeneas Aeneas.Std Result ControlFlow Error

namespace StackEffect

variable {R MB : Usize}

theorem drain_link_up_eq {U : Type} (UpperInst : Upper U) (self : Stack R MB) (upper : U) :
    Stack.drain_link_up UpperInst self upper = (do
  let (l, i, upper1) ←
    Stack.drain_link_up_loop UpperInst self.link self.ip upper self.last_now
      false
  let self1 ← Stack.sync_link_due { self with link := l, ip := i }
  ok (self1, upper1)
  ) := by
  rfl

end StackEffect
