import StackProofs.Effect.Stack.DrainRelExact
import IpLayer.Top.Rfc.NoticeDoneAddress
import IpLayer.Top.Rfc.NoticeDoneRouter
import IpLayer.Top.Rfc.Hosts

/-! # The link drain with IP's exact answers, for every queued notice

IP proves exactly what every link notice does (`IpLayerTop.notice_unreachable_done`,
`notice_parameters_same_done`, `notice_address_done`, `notice_parameters_new_done`):
IP answers `Done`, the RFC host takes the one event the notice names, and its
state is exactly the one the theorem names. An address report that changes
what `rfc/ip` reads, or parameters naming a new router, reconfigure IP
(`Ip::apply6`): the configuration takes the new IPv6 gateway, IP holds the
addresses the link reported unique, the IPv6 route cache is dropped and the
owed messages are revalidated against the new addresses and gateway.

`NoticeSpec` states, for one queued notice, exactly the IP state, the
configuration, the IPv6 addresses and the RFC state IP reaches.
`drain_link_up_rel_exact_all`: before both link deadlines, the drain hands
every queued notice (then the router report it may retry) to IP in order,
and each step is exactly what `NoticeSpec` says (`ExactChain`), with IP
related at the end to the RFC state the chain reaches. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerHost

set_option autoImplicit false

namespace StackDifftest

variable {R MB : Usize}

/-- The RFC event IP's exact theorems name for any queued notice. -/
def NoticeEvAll : fictionet_layer_link.OwedUp → Whole.Ev → Prop
  | .Unreachable hop _, ev => ev = .linkUnreachable (RfcFormIpReading.ipAddrOf (.V6 (core.num.U128.to_be_bytes hop)))
  | .Unreachable4 hop, ev => ev = .linkUnreachable (RfcFormIpReading.ipAddrOf (.V4 (core.num.U32.to_be_bytes hop)))
  | .Parameters p, ev => ev = .linkMtu (RfcFormIpReading.ipLinkParametersOf p)
  | .Address r, ev => ev = .linkAddress (RfcFormIpReading.ipAddressReportOf r)

/-- The RFC state after IP reconfigures from the table `six1`, from the RFC
state `q0` with the IPv6 addresses and router `v`: the addresses the link
reported unique held, the IPv6 route cache dropped, the owed messages
revalidated against the new gateway and addresses. -/
def reconfigState (q0 : Whole.State) (v : Whole.Six) (six1 : Configured6) : Whole.State :=
  { q0 with
    six := { v with held := v.assigned }
    paths := { q0.paths with routes := q0.paths.routes.filter (fun e => !e.key.ipv6) }
    owed := q0.owed.filterMap
      (IpLayerDropTo.revalidate_frame6 (IpLayerSix.gatewayOf six1)
        ⟨IpLayerSix.assignedFrom six1 0, IpLayerHost.configuredCidrs six1⟩) }

/-- **One queued notice, exactly**: IP at `ip` under the configuration `c`,
the IPv6 addresses `e6` and the RFC state `q` takes the notice and reaches
`ip'`, `c'`, `e6'`, `q'`, as IP's exact theorem for that notice names them. -/
def NoticeSpec (now : U64) (item : fictionet_layer_link.OwedUp) (ip : StackIp R MB) (c : Config)
    (e6 : Addresses6) (q : Whole.State) (ip' : StackIp R MB) (c' : Config) (e6' : Addresses6)
    (q' : Whole.State) : Prop :=
  match item with
  | .Unreachable hop token =>
    c' = c ∧ e6' = e6 ∧
      q' = IpLayerDropTo.hopLost (.V6 (core.num.U128.to_be_bytes hop)) q ∧
      ip' = { ip with
        host := { ip.host with
          icmp := ip'.host.icmp
          redirect4_set := IpLayerDropTo.holdsPast ip.host (.V6 (core.num.U128.to_be_bytes hop)) }
        deferred_at := ip'.deferred_at
        retry := ip'.retry
        failed_v6 := token }
  | .Unreachable4 hop =>
    c' = c ∧ e6' = e6 ∧
      q' = IpLayerDropTo.hopLost (.V4 (core.num.U32.to_be_bytes hop)) q ∧
      ip' = { ip with
        host := { ip.host with
          icmp := ip'.host.icmp
          redirect4_set := IpLayerDropTo.holdsPast ip.host (.V4 (core.num.U32.to_be_bytes hop)) }
        deferred_at := ip'.deferred_at
        retry := ip'.retry }
  | .Parameters p =>
    if p.router = ip.host.six.router then
      c' = c ∧ e6' = e6 ∧
        q' = { q with linkMtu6 := linkMtuAfter c.mtu.val q.linkMtu6 (RfcFormIpReading.ipLinkParametersOf p) } ∧
        ip' = { ip with
          host := { ip.host with
            link_mtu6 := ip'.host.link_mtu6
            payload_max := (ip.host.payload_max.1, ip'.host.payload_max.2) }
          deferred_at := ip'.deferred_at
          retry := ip'.retry } ∧
        (1280 ≤ p.link_mtu.val → ip'.host.link_mtu6.val = min ip.host.config.mtu.val p.link_mtu.val ∧
          ip'.host.payload_max.2.val = ip'.host.link_mtu6.val - 40) ∧
        (p.link_mtu.val < 1280 → ip'.host = ip.host)
    else
      ∃ (host : Host (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
          (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
          (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
          (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize))
        (s2 : StackIp R MB),
        Host.link_parameters (StackEffect.stackMem R MB) ip.host p = ok host ∧
        host = { ip.host with
          link_mtu6 := host.link_mtu6
          payload_max := (ip.host.payload_max.1, host.payload_max.2) } ∧
        IpLayerSix.Apply6Post (StackEffect.stackMem R MB)
          { ip with host := { host with six := { ip.host.six with router := p.router } } }
          (IpLayerHost.callNow now) q.owed s2 ∧
        ip' = { s2 with deferred_at := ip'.deferred_at, retry := ip'.retry } ∧
        c' = { c with gateway6 := IpLayerSix.gatewayOf { ip.host.six with router := p.router } } ∧
        e6' = ⟨IpLayerSix.assignedFrom { ip.host.six with router := p.router } 0,
            IpLayerHost.configuredCidrs ip.host.six⟩ ∧
        q' = reconfigState
          { q with linkMtu6 := linkMtuAfter c.mtu.val q.linkMtu6 (RfcFormIpReading.ipLinkParametersOf p) }
          { q.six with router := (RfcFormIpReading.ipLinkParametersOf p).router }
          { ip.host.six with router := p.router }
  | .Address r =>
    if (q.six.report (RfcFormIpReading.ipAddressReportOf r)).configured = q.six.configured then
      c' = c ∧ e6' = e6 ∧ q' = q ∧ ip' = { ip with deferred_at := ip'.deferred_at, retry := ip'.retry }
    else
      ∃ (six1 : Configured6) (s2 : StackIp R MB),
        six1.addresses = ip.host.six.addresses ∧ six1.len = ip.host.six.len ∧
        six1.gateway = ip.host.six.gateway ∧ six1.router = ip.host.six.router ∧
        six1.changes = ip.host.six.changes ∧
        (q.six.report (RfcFormIpReading.ipAddressReportOf r)).configured = IpLayerSend.configuredOf six1 ∧
        IpLayerSix.Apply6Post (StackEffect.stackMem R MB) { ip with host := { ip.host with six := six1 } }
          (IpLayerHost.callNow now) q.owed s2 ∧
        ip' = { s2 with deferred_at := ip'.deferred_at, retry := ip'.retry } ∧
        c' = { c with gateway6 := IpLayerSix.gatewayOf six1 } ∧
        e6' = ⟨IpLayerSix.assignedFrom six1 0, IpLayerHost.configuredCidrs six1⟩ ∧
        q' = reconfigState q (q.six.report (RfcFormIpReading.ipAddressReportOf r)) six1

/-- The notices `items`, handed to IP in order at `now`, from IP at `ip`
under `c`, `e6` and the RFC state `q` after the log `log`: each adds the one
event IP's exact theorem names, at the call's clock and on time, the notice
handed below with `Done`, and reaches exactly the next state (`NoticeSpec`);
the last reached is `ip'`, `c'`, `e6'`, `q'`. -/
def ExactChain (H : Whole.Hosts) (now : U64) :
    List Whole.Ev → StackIp R MB → Config → Addresses6 → Whole.State →
      List fictionet_layer_link.OwedUp → List Whole.Ev → List IpLayerTop.IpEv →
      StackIp R MB → Config → Addresses6 → Whole.State → Prop
  | _, ip, c, e6, q, [], es, hs, ip', c', e6', q' =>
    es = [] ∧ hs = [] ∧ ip' = ip ∧ c' = c ∧ e6' = e6 ∧ q' = q
  | log, ip, c, e6, q, item :: items, es, hs, ip', c', e6', q' =>
    ∃ ev, ∃ delivered : StackIp R MB, ∃ c1 e61 q1 es' hs',
      let failure := if delivered.failed_v6 = 0#u64 then none else some delivered.failed_v6
      let observed : List IpLayerTop.IpEv := failure.toList.map fun token => Machines.Calls.Ev.failedUp token.val
      es = ev :: es' ∧ hs = (noticeCalls item ++ observed) ++ hs' ∧
      NoticeEvAll item ev ∧ NoticeSpec now item ip c e6 q delivered c1 e61 q1 ∧
      (Whole.wholeAnyIds4 H ipChoices).At ((Whole.wholeAnyIds4 H ipChoices).clock log now) [ev] ∧
      Machines.Calls.OnTime (Whole.wholeAnyIds4 H ipChoices) log [ev]
        ((Whole.wholeAnyIds4 H ipChoices).clock log now) ((Whole.wholeAnyIds4 H ipChoices).clock log now) ∧
      ExactChain H now (log ++ [ev]) { delivered with failed_v6 := 0#u64 } c1 e61 q1 items es' hs' ip' c' e6' q'

/-- A configuration that is `c₀` but for its IPv6 gateway stays one when
that gateway changes. -/
theorem gatewayOf_with {c₀ c : Config} (hc : IpLayerTop.GatewayOf c₀ c) (g : U128) :
    IpLayerTop.GatewayOf c₀ { c with gateway6 := g } := by
  unfold IpLayerTop.GatewayOf at hc ⊢
  rw [hc]

/-- A notice keeps IP's clock. -/
theorem NoticeSpec.now_eq {now : U64} {item : fictionet_layer_link.OwedUp} {ip ip' : StackIp R MB}
    {c c' : Config} {e6 e6' : Addresses6} {q q' : Whole.State}
    (h : NoticeSpec now item ip c e6 q ip' c' e6' q') : ip'.host.now = ip.host.now := by
  cases item with
  | Unreachable hop _ =>
    have shape := h.2.2.2
    rw [shape]
  | Unreachable4 hop =>
    have shape := h.2.2.2
    rw [shape]
  | Parameters p =>
    dsimp only [NoticeSpec] at h
    by_cases hsame : p.router = ip.host.six.router
    · rw [ite_eq_left hsame] at h
      have shape := h.2.2.2.1
      rw [shape]
    · rw [ite_eq_right hsame] at h
      obtain ⟨host, s2, h⟩ := h
      have hhost := h.2.1
      have post := h.2.2.1
      have shape := h.2.2.2.1
      rw [shape, post.shape]
      show host.now = ip.host.now
      rw [hhost]
  | Address r =>
    dsimp only [NoticeSpec] at h
    by_cases same : (q.six.report (RfcFormIpReading.ipAddressReportOf r)).configured = q.six.configured
    · rw [ite_eq_left same] at h
      have shape := h.2.2.2
      rw [shape]
    · rw [ite_eq_right same] at h
      obtain ⟨six1, s2, h⟩ := h
      have post := h.2.2.2.2.2.2.1
      have shape := h.2.2.2.2.2.2.2.1
      rw [shape, post.shape]

/-- **One queued notice, exactly, for every notice.** -/
theorem queued_notice_exact_all {H : Whole.Hosts} {c₀ : Config} {e4 : List Cidr4} {g4 : List U32}
    {g6 : List U128} {ct : Whole.State → Prop} (hH : IpLayerTop.HostsOf H c₀ e4 g4 g6) {c : Config}
    (hc : IpLayerTop.GatewayOf c₀ c) {e6 : Addresses6}
    {ip : StackIp R MB} {log : List Whole.Ev} {calls : List IpLayerTop.IpEv} {q : Whole.State}
    (hrq : IpAt H c e4 e6 g4 g6 ct ip log calls q) (now : U64) (item : fictionet_layer_link.OwedUp) :
    ∃ ip' ev c' e6' q', deliver_link_up_notice ip now (LinkLayerState.queuedNotice item) = ok (true, ip') ∧
      NoticeEvAll item ev ∧ NoticeSpec now item ip c e6 q ip' c' e6' q' ∧
      (Whole.wholeAnyIds4 H ipChoices).At ((Whole.wholeAnyIds4 H ipChoices).clock log now) [ev] ∧
      Machines.Calls.OnTime (Whole.wholeAnyIds4 H ipChoices) log [ev]
        ((Whole.wholeAnyIds4 H ipChoices).clock log now) ((Whole.wholeAnyIds4 H ipChoices).clock log now) ∧
      IpLayerTop.GatewayOf c₀ c' ∧
      IpAt H c' e4 e6' g4 g6 ct ip' (log ++ [ev]) (calls ++ noticeCalls item) q' := by
  cases item with
  | Unreachable hop token =>
    obtain ⟨ip', d, shape⟩ :=
      IpLayerTop.notice_unreachable_done (StackEffect.stackMem R MB) H hrq now
        { next_hop := .V6 (core.num.U128.to_be_bytes hop), resolution := token, packet := fictionet_layer_link.EMPTY_PACKET.to_slice }
    exact ⟨ip', _, c, e6, _, deliver_of_done d.arrive, rfl, ⟨rfl, rfl, rfl, shape⟩, d.at_, d.onTime, hc, d.rel⟩
  | Unreachable4 hop =>
    obtain ⟨ip', d, shape⟩ :=
      IpLayerTop.notice_unreachable_done (StackEffect.stackMem R MB) H hrq now
        { next_hop := .V4 (core.num.U32.to_be_bytes hop), resolution := 0#u64, packet := fictionet_layer_link.EMPTY_PACKET.to_slice }
    exact ⟨ip', _, c, e6, _, deliver_of_done d.arrive, rfl, ⟨rfl, rfl, rfl, shape⟩, d.at_, d.onTime, hc, d.rel⟩
  | Parameters p =>
    by_cases hsame : p.router = ip.host.six.router
    · obtain ⟨ip', d, shape, hi, lo⟩ :=
        IpLayerTop.notice_parameters_same_done (StackEffect.stackMem R MB) H hrq now p hsame
      refine ⟨ip', _, c, e6, _, deliver_of_done d.arrive, rfl, ?_, d.at_, d.onTime, hc, d.rel⟩
      dsimp only [NoticeSpec]
      rw [ite_eq_left hsame]
      exact ⟨rfl, rfl, rfl, shape, hi, lo⟩
    · obtain ⟨host, s2, ip', run, hhost, post, d, shape⟩ :=
        IpLayerTop.notice_parameters_new_done (StackEffect.stackMem R MB) H c₀ e4 g4 g6 hH hc hrq now p
          (fun e => hsame e)
      refine ⟨ip', _, _, _, _, deliver_of_done d.arrive, rfl, ?_, d.at_, d.onTime,
        gatewayOf_with hc _, d.rel⟩
      dsimp only [NoticeSpec]
      rw [ite_eq_right hsame]
      exact ⟨host, s2, run, hhost, post, shape, rfl, rfl, rfl⟩
  | Address r =>
    have done := IpLayerTop.notice_address_done (StackEffect.stackMem R MB) H c₀ e4 g4 g6 hH hc hrq now r
    by_cases same : (q.six.report (RfcFormIpReading.ipAddressReportOf r)).configured = q.six.configured
    · obtain ⟨ip', d, shape⟩ := done.1 same
      refine ⟨ip', _, c, e6, q, deliver_of_done d.arrive, rfl, ?_, d.at_, d.onTime, hc, d.rel⟩
      dsimp only [NoticeSpec]
      rw [ite_eq_left same]
      exact ⟨rfl, rfl, rfl, shape⟩
    · obtain ⟨six1, s2, ip', ha, hl, hg, hr, hch, hconf, post, d, shape⟩ := done.2 same
      refine ⟨ip', _, _, _, _, deliver_of_done d.arrive, rfl, ?_, d.at_, d.onTime,
        gatewayOf_with hc _, d.rel⟩
      dsimp only [NoticeSpec]
      rw [ite_eq_right same]
      exact ⟨six1, s2, ha, hl, hg, hr, hch, hconf, post, shape, rfl, rfl, rfl⟩

/-- **The drain with IP's exact answers, for every queued notice.** Before
both link deadlines, for an IP related at the RFC state `q` under a
configuration `c` that is the hosts' `c₀` but for its IPv6 gateway: the
drain returns, owes nothing up, keeps the link's owed frames, its due times
and its ND state but the router told, keeps IP's clock, and hands every
queued notice (then the router report it may retry, `drainRetry`) to IP in
order, each step exactly as IP's theorem for that notice says
(`ExactChain`); IP ends related to the RFC state the chain reaches, under the
configuration and IPv6 addresses the chain reaches. -/
theorem drain_link_up_rel_exact_all {U : Type} (UpperInst : Upper U)
    (hupper : ∀ u, ∃ u', UpperInst.unblocked u = ok u')
    (hfailed : ∀ u now token, ∃ u', UpperInst.failed_v6 u now token = ok u')
    {H : Whole.Hosts} {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} (hH : IpLayerTop.HostsOf H c₀ e4 g4 g6) :
    ∀ (n : Nat) (l : LinkLayerState.ArrayLink) (ip : StackIp R MB) (upper : U) (now : U64)
      (log : List Whole.Ev) (calls : List IpLayerTop.IpEv) (c : Config) (e6 : Addresses6) (q : Whole.State),
      IpLayerTop.GatewayOf c₀ c → IpAt H c e4 e6 g4 g6 ct ip log calls q →
      l.owed_up_len.val = n → l.owed_up_start.val < 32 →
      l.now.val < l.due.val → now.val < l.due.val → max now.val l.now.val < l.arp_due.val →
      l.upward_notices.val ≤ 32 → l.nd.router_next.val < 2 →
      ∃ l' ip' upper' es hs c' e6' q', Stack.drain_link_up_loop UpperInst l ip upper now false = ok (l', ip', upper') ∧
        l'.owed_up_len = 0#usize ∧ l'.now.val < l'.due.val ∧
        l'.owed_len = l.owed_len ∧ l'.owed = l.owed ∧ l'.owed_start = l.owed_start ∧
        l'.due = l.due ∧ l'.arp_due = l.arp_due ∧ l'.nd = { l.nd with router_told := l'.nd.router_told } ∧
        ip'.host.now = ip.host.now ∧
        ExactChain H now log ip c e6 q
          (LinkLayerState.ringElems l.owed_up.val l.owed_up_start.val n 32 ++ drainRetry l n) es hs
          ip' c' e6' q' ∧
        IpLayerTop.GatewayOf c₀ c' ∧
        IpAt H c' e4 e6' g4 g6 ct ip' (log ++ es) (calls ++ hs) q' := by
  suffices key : ∀ (m n : Nat) (l : LinkLayerState.ArrayLink) (ip : StackIp R MB) (upper : U) (now : U64)
      (log : List Whole.Ev) (calls : List IpLayerTop.IpEv) (c : Config) (e6 : Addresses6) (q : Whole.State),
      n + untoldRouter l = m →
      IpLayerTop.GatewayOf c₀ c → IpAt H c e4 e6 g4 g6 ct ip log calls q →
      l.owed_up_len.val = n → l.owed_up_start.val < 32 →
      l.now.val < l.due.val → now.val < l.due.val → max now.val l.now.val < l.arp_due.val →
      l.upward_notices.val ≤ 32 → l.nd.router_next.val < 2 →
      ∃ l' ip' upper' es hs c' e6' q', Stack.drain_link_up_loop UpperInst l ip upper now false = ok (l', ip', upper') ∧
        l'.owed_up_len = 0#usize ∧ l'.now.val < l'.due.val ∧
        l'.owed_len = l.owed_len ∧ l'.owed = l.owed ∧ l'.owed_start = l.owed_start ∧
        l'.due = l.due ∧ l'.arp_due = l.arp_due ∧ l'.nd = { l.nd with router_told := l'.nd.router_told } ∧
        ip'.host.now = ip.host.now ∧
        ExactChain H now log ip c e6 q
          (LinkLayerState.ringElems l.owed_up.val l.owed_up_start.val n 32 ++ drainRetry l n) es hs
          ip' c' e6' q' ∧
        IpLayerTop.GatewayOf c₀ c' ∧
        IpAt H c' e4 e6' g4 g6 ct ip' (log ++ es) (calls ++ hs) q' by
    intro n l ip upper now log calls c e6 q
    exact key _ n l ip upper now log calls c e6 q rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
  intro n l ip upper now log calls c e6 q measure hc hrel hlen hstart hlnow hnow harp hnotices hnext
  cases n with
  | zero =>
    have hzero : l.owed_up_len = 0#usize := by scalar_tac
    refine ⟨l, ip, upper, [], [], c, e6, q, drain_link_up_empty_before_due UpperInst l ip upper now hzero hnow
      (by omega), hzero, hlnow, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hc, ?_⟩
    · rw [drainRetry_zero, LinkLayerState.ringElems_zero]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simpa using hrel
  | succ n =>
    obtain ⟨item, l2, -, hpull, -, hst, hlen2, hclock, harp2, holen, ho, host, hdue, harpEq, hnd, hring, -,
      hcap, huntold⟩ :=
      pull_owed_up_before_due_with_order l now n hlen hstart hlnow hnow harp hnotices hnext
    have hlist : LinkLayerState.ringElems l.owed_up.val l.owed_up_start.val (n + 1) 32 ++ drainRetry l (n + 1) =
        item :: (LinkLayerState.ringElems l2.owed_up.val l2.owed_up_start.val (n + (retried l).length) 32 ++
          drainRetry l2 (n + (retried l).length)) := by
      rw [hlen2] at hring
      rw [← drainRetry_step hlen hcap hnd huntold, ← List.append_assoc, hring, List.cons_append]
    rw [hlist]
    obtain ⟨delivered, ev, c1, e61, q1, del, hev, spec, at_, onTime, hc1, hrel1⟩ :=
      queued_notice_exact_all hH hc hrel now item
    let ip1 := { delivered with failed_v6 := 0#u64 }
    let failure := if delivered.failed_v6 = 0#u64 then none else some delivered.failed_v6
    let observed : List IpLayerTop.IpEv := failure.toList.map fun token => Machines.Calls.Ev.failedUp token.val
    have read : StackEffect.takeResolutionFailure delivered = ok (failure, ip1) :=
      read_notice_failure delivered
    have afterRead := hrel1.read_failed_v6
    have afterRead' := afterRead
    change IpAt _ _ _ _ _ _ _ ip1 _ ((calls ++ noticeCalls item) ++ observed) _ at afterRead'
    rw [List.append_assoc] at afterRead'
    obtain ⟨informed, upper1, handed, told⟩ := dispatch_notice UpperInst hupper hfailed upper now failure
    have step := StackEffect.drain_link_up_loop_step_up_notice UpperInst l l2 ip delivered ip1
      upper informed upper1 now failure _ hpull del read handed told
    obtain ⟨l', ip', upper', es', hs', c', e6', q', run, hup, hnow', holen', ho', host', hdue', harp', hnd',
      clock', chain, hc', hrel'⟩ :=
      ih (n + (retried l).length + untoldRouter l2) (by omega) (n + (retried l).length) l2 ip1 upper1 now
        (log ++ [ev]) (calls ++ (noticeCalls item ++ observed)) c1 e61 q1 rfl hc1 afterRead' hlen2 hst hclock
        (by rw [hdue]; exact hnow)
        (by have later := harp2; rw [harpEq] at later ⊢; omega) (by rw [hcap]; exact hnotices) (by rw [hnd]; exact hnext)
    have nd : l'.nd = { l.nd with router_told := l'.nd.router_told } := by
      rw [hnd', hnd]
    refine ⟨l', ip', upper', ev :: es', (noticeCalls item ++ observed) ++ hs', c', e6', q', step.trans run, hup, hnow',
      holen'.trans holen, ho'.trans ho, host'.trans host, hdue'.trans hdue, harp'.trans harpEq, nd,
      clock'.trans spec.now_eq, ⟨ev, delivered, c1, e61, q1, es', hs', rfl, rfl, hev, spec, at_, onTime, chain⟩,
      hc', ?_⟩
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hrel'

/-- `drain_link_up_rel_exact_all` for a link the link's invariant holds of:
the invariant bounds the ordinary notice limit (`upward_notices_le_of_inv`). -/
theorem drain_link_up_rel_exact_all_of_inv {U : Type} (UpperInst : Upper U)
    (hupper : ∀ u, ∃ u', UpperInst.unblocked u = ok u')
    (hfailed : ∀ u now token, ∃ u', UpperInst.failed_v6 u now token = ok u')
    {H : Whole.Hosts} {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} (hH : IpLayerTop.HostsOf H c₀ e4 g4 g6)
    (n : Nat) (l : LinkLayerState.ArrayLink) (ip : StackIp R MB) (upper : U) (now : U64)
    (log : List Whole.Ev) (calls : List IpLayerTop.IpEv) (c : Config) (e6 : Addresses6) (q : Whole.State)
    (hc : IpLayerTop.GatewayOf c₀ c) (hrel : IpAt H c e4 e6 g4 g6 ct ip log calls q)
    (hlen : l.owed_up_len.val = n) (hstart : l.owed_up_start.val < 32)
    (hlnow : l.now.val < l.due.val) (hnow : now.val < l.due.val)
    (harp : max now.val l.now.val < l.arp_due.val) (hlink : LinkInvOf l) :
    ∃ l' ip' upper' es hs c' e6' q', Stack.drain_link_up_loop UpperInst l ip upper now false = ok (l', ip', upper') ∧
      l'.owed_up_len = 0#usize ∧ l'.now.val < l'.due.val ∧
      l'.owed_len = l.owed_len ∧ l'.owed = l.owed ∧ l'.owed_start = l.owed_start ∧
      l'.due = l.due ∧ l'.arp_due = l.arp_due ∧ l'.nd = { l.nd with router_told := l'.nd.router_told } ∧
      ip'.host.now = ip.host.now ∧
      ExactChain H now log ip c e6 q
        (LinkLayerState.ringElems l.owed_up.val l.owed_up_start.val n 32 ++ drainRetry l n) es hs
        ip' c' e6' q' ∧
      IpLayerTop.GatewayOf c₀ c' ∧
      IpAt H c' e4 e6' g4 g6 ct ip' (log ++ es) (calls ++ hs) q' :=
  drain_link_up_rel_exact_all UpperInst hupper hfailed hH n l ip upper now log calls c e6 q hc hrel hlen hstart hlnow
    hnow harp (upward_notices_le_of_inv hlink) (router_next_lt_of_inv hlink)

end StackDifftest
