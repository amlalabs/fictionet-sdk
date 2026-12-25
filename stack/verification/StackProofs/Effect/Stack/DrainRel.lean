import IpLayer.Top.Rfc.IpRelDeferred
import StackProofs.Effect.Stack.DrainPull
import IpLayer.Top.Rfc.NoticeAddress
import IpLayer.Top.Rfc.NoticeLink
import StackProofs.Lemmas.LinkNotices

/-! # The link drain over IP's relation to the RFC host

`drain_link_up` hands IP every notice the link queued. An address report or a
parameter notice naming a new router makes IP rebuild its IPv6 addresses and
gateway (`Ip.apply6`), and revalidate the ICMP messages it owes. IP's top
relation `IpLayerTop.IpRelHosts` follows that configuration as it changes,
and IP proves each link notice keeps it (`IpLayerTop.IpArrives`).

`drain_link_up_rel`: before both link deadlines, the drain returns, owes
nothing up, keeps the link's owed frames, timers and ND state but the router
told, and IP's clock, and leaves IP related to the RFC run grown by the
events of the queued notices, in queue order, then of the router report the
drain may retry (`NoticeLog`, `drainRetry`). `drain_link_up_rel_exact`
(`DrainRelExact.lean`) gives the exact events, calls and RFC state when the
notices keep IP's IPv6 addresses and router. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerHost

set_option autoImplicit false

namespace StackDifftest

variable {R MB : Usize}

/-- The calls one queued notice `b` adds to IP's history, as IP's `arrive`
clause gives them for a notice IP answers `Done`: the notice handed below
and IP's answer, or, while IP owes an output and the RFC host may leave the
notice untaken after the log `log`, the notice offered. -/
def NoticeCalls (H : Whole.Hosts) (log : List Whole.Ev) (calls : List IpLayerTop.IpEv)
    (b : fictionet_interface_packets.ToIp (Slice U8)) (added : List IpLayerTop.IpEv) : Prop :=
  added = (.below b :: Machines.Calls.answer .Done : List IpLayerTop.IpEv) ∨
    (added = [.offered b] ∧
      (Whole.wholeAnyIds4 H ipChoices).controlOnly log
        (RfcFormIpReading.ipReading.below (Machines.Calls.downs calls) (.record b)))

/-- The RFC events `es` and the calls `hs` the notices `bs`, handed to IP in
order at `now`, add to the log `log` and the history `calls`: each notice
adds its own events, at the call's clock and on time, and its own calls
(`NoticeCalls`), after those of the notices before it. -/
def NoticeLog (H : Whole.Hosts) (now : U64) :
    List Whole.Ev → List IpLayerTop.IpEv → List (fictionet_interface_packets.ToIp (Slice U8)) →
      List Whole.Ev → List IpLayerTop.IpEv → Prop
  | _, _, [], es, hs => es = [] ∧ hs = []
  | log, calls, b :: bs, es, hs => ∃ e1 h1, ∃ failure : Option U64, ∃ es' hs',
      let read : List IpLayerTop.IpEv := failure.toList.map fun token => Machines.Calls.Ev.failedUp token.val
      es = e1 ++ es' ∧ hs = (h1 ++ read) ++ hs' ∧
      NoticeCalls H log calls b h1 ∧
      (Whole.wholeAnyIds4 H ipChoices).At ((Whole.wholeAnyIds4 H ipChoices).clock log now) e1 ∧
      Machines.Calls.OnTime (Whole.wholeAnyIds4 H ipChoices) log e1
        ((Whole.wholeAnyIds4 H ipChoices).clock log now) ((Whole.wholeAnyIds4 H ipChoices).clock log now) ∧
      NoticeLog H now (log ++ e1) (calls ++ (h1 ++ read)) bs es' hs'

/-- IP's table update after an address report: with the IPv6 table
changed, `Ip.apply6` rebuilds IP's addresses and gateway; either way IP's
clock stays. -/
private theorem apply6_or_keep_now (ip : StackIp R MB) {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128} {q : Whole.State}
    (hinv : IpLayerSend.IpInv (StackEffect.stackMem R MB) c e4 e6 g4 g6 ip q) (now : U64)
    (six' : Configured6) (haddr : six'.addresses = ip.host.six.addresses) (hlen : six'.len = ip.host.six.len)
    (changed : Bool) :
    ∃ ip1, (if changed then Ip.apply6 (StackEffect.stackMem R MB) { ip with host := { ip.host with six := six' } } now
        else ok { ip with host := { ip.host with six := six' } }) = ok ip1 ∧ ip1.host.now = ip.host.now := by
  cases changed with
  | false => exact ⟨_, rfl, rfl⟩
  | true =>
    obtain ⟨s6, hs6, -, -⟩ := hinv.addr6
    have fit : IpLayerSend.SixFit (StackEffect.stackMem R MB) { ip.host with six := six' } :=
      { valid := by
          show ∀ e ∈ six'.addresses.val.take six'.len.val, _
          rw [haddr, hlen]; exact hinv.sixFit.valid
        limit := by show six'.len.val ≤ _; rw [hlen]; exact hinv.sixFit.limit
        arena := fun s h => by show six'.len.val ≤ _; rw [hlen]; exact hinv.sixFit.arena s h
        mtu := by show six'.len.val ≠ 0 → _; rw [hlen]; exact hinv.sixFit.mtu }
    obtain ⟨s2, post⟩ := IpLayerSix.apply6_spec _ hinv.memLaws
      { ip with host := { ip.host with six := six' } } now (by show six'.len.val ≤ 8; rw [hlen]; exact hinv.sixLen)
      fit s6 hs6 hinv.routes6Empty q.owed hinv.owed hinv.icmpCountHalf
    exact ⟨s2, post.run, by rw [post.shape]⟩

/-- IP takes every queued link notice and keeps its clock. -/
theorem deliver_notice_now (ip : StackIp R MB) (now : U64) (item : fictionet_layer_link.OwedUp)
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State} (hinv : IpLayerSend.IpInv (StackEffect.stackMem R MB) c e4 e6 g4 g6 ip q) :
    ∃ ip', deliver_link_up_notice ip now (LinkLayerState.queuedNotice item) = ok (true, ip') ∧
      ip'.host.now = ip.host.now := by
  cases item with
  | Address r =>
    have six : ∃ ip1, Ip.address6 (StackEffect.stackMem R MB) ip (Machines.callNow now) r = ok ip1 ∧
        ip1.host.now = ip.host.now := by
      cases r with
      | Assigned a =>
        obtain ⟨asg, ch, hloop⟩ := IpLayerSix.address6_loop0_ok a _ ip.host.six false 0#usize hinv.sixLen rfl
        obtain ⟨ip1, run, now1⟩ := apply6_or_keep_now ip hinv (Machines.callNow now)
          { ip.host.six with assigned := asg } rfl rfl ch
        exact ⟨ip1, by unfold Ip.address6; simp only [hloop, bind_ok]; exact run, now1⟩
      | Duplicate a d =>
        obtain ⟨asg, ch, hloop⟩ := IpLayerSix.address6_loop1_ok a _ ip.host.six false 0#usize hinv.sixLen rfl
        obtain ⟨ip1, run, now1⟩ := apply6_or_keep_now ip hinv (Machines.callNow now)
          { ip.host.six with assigned := asg } rfl rfl ch
        exact ⟨ip1, by unfold Ip.address6; simp only [hloop, bind_ok]; exact run, now1⟩
      | Invalid a =>
        obtain ⟨asg, ch, hloop⟩ := IpLayerSix.address6_loop2_ok a _ ip.host.six false 0#usize hinv.sixLen rfl
        obtain ⟨ip1, run, now1⟩ := apply6_or_keep_now ip hinv (Machines.callNow now)
          { ip.host.six with assigned := asg } rfl rfl ch
        exact ⟨ip1, by unfold Ip.address6; simp only [hloop, bind_ok]; exact run, now1⟩
      | Deprecated a =>
        obtain ⟨dep, ch, hloop⟩ := IpLayerSix.deprecate6_loop_ok a true _ ip.host.six false 0#usize hinv.sixLen rfl
        obtain ⟨ip1, run, now1⟩ := apply6_or_keep_now ip hinv (Machines.callNow now)
          { ip.host.six with deprecated := dep } rfl rfl ch
        exact ⟨ip1, by unfold Ip.address6 Ip.deprecate6; simp only [hloop, bind_ok]; exact run, now1⟩
      | Preferred a =>
        obtain ⟨dep, ch, hloop⟩ := IpLayerSix.deprecate6_loop_ok a false _ ip.host.six false 0#usize hinv.sixLen rfl
        obtain ⟨ip1, run, now1⟩ := apply6_or_keep_now ip hinv (Machines.callNow now)
          { ip.host.six with deprecated := dep } rfl rfl ch
        exact ⟨ip1, by unfold Ip.address6 Ip.deprecate6; simp only [hloop, bind_ok]; exact run, now1⟩
    obtain ⟨ip1, run1, clock1⟩ := six
    obtain ⟨ip2, run2, host2, -⟩ := lower_progress_frame ip1
    refine ⟨ip2, ?_, by rw [host2]; exact clock1⟩
    change deliver_link_up_notice ip now (.Address r) = _
    rw [deliver_address_eq, run1, bind_ok, run2, bind_ok]
  | Parameters p =>
    obtain ⟨host, q', post⟩ := IpLayerSend.link_parameters_inv _ c e4 e6 g4 g6 ip q hinv p
    have hinv1 := post.inv
    have six : ∃ ip1, Ip.router6 (StackEffect.stackMem R MB) { ip with host } (Machines.callNow now) p.router =
        ok ip1 ∧ ip1.host.now = host.now := by
      by_cases hsame : host.six.router = p.router
      · refine ⟨{ ip with host }, ?_, rfl⟩
        unfold Ip.router6
        simp [hsame]
      · obtain ⟨s6, hs6, -, -⟩ := hinv1.addr6
        obtain ⟨s2, post2⟩ := IpLayerSix.apply6_spec _ hinv1.memLaws
          { ip with host := { host with six := { host.six with router := p.router } } } (Machines.callNow now)
          hinv1.sixLen ⟨hinv1.sixFit.valid, hinv1.sixFit.limit, hinv1.sixFit.arena, hinv1.sixFit.mtu⟩
          s6 hs6 hinv1.routes6Empty q'.owed hinv1.owed hinv1.icmpCountHalf
        refine ⟨s2, ?_, by rw [post2.shape]⟩
        unfold Ip.router6
        have hb : (host.six.router != p.router) = true := by simpa using hsame
        simp only [hb, ↓reduceIte]
        exact post2.run
    obtain ⟨ip1, run1, clock1⟩ := six
    obtain ⟨ip2, run2, host2, -⟩ := lower_progress_frame ip1
    refine ⟨ip2, ?_, by rw [host2, clock1]; exact post.now_eq⟩
    change deliver_link_up_notice ip now (.Parameters p) = _
    rw [deliver_parameters_eq, post.run, bind_ok, run1, bind_ok, run2, bind_ok]
  | Unreachable hop token =>
    obtain ⟨ip1, run1, clock1, -⟩ := IpLayerDropTo.unreachable_spec _ c e4 e6 g4 g6 ip q hinv
      (.V6 (core.num.U128.to_be_bytes hop)) token
    obtain ⟨ip2, run2, host2, -⟩ := lower_progress_frame ip1
    refine ⟨ip2, ?_, by rw [host2]; exact clock1⟩
    change deliver_link_up_notice ip now (.Unreachable _) = _
    rw [deliver_unreachable_eq]
    exact (by rw [run1, bind_ok, run2, bind_ok])
  | Unreachable4 hop =>
    obtain ⟨ip1, run1, clock1, -⟩ := IpLayerDropTo.unreachable_spec _ c e4 e6 g4 g6 ip q hinv
      (.V4 (core.num.U32.to_be_bytes hop)) 0#u64
    obtain ⟨ip2, run2, host2, -⟩ := lower_progress_frame ip1
    refine ⟨ip2, ?_, by rw [host2]; exact clock1⟩
    change deliver_link_up_notice ip now (.Unreachable _) = _
    rw [deliver_unreachable_eq]
    exact (by rw [run1, bind_ok, run2, bind_ok])

/-- IP's `arrive` clause for every notice the link queues. -/
theorem queued_notice_arrives {H : Whole.Hosts} {c₀ : Config} {e4 : List Cidr4} {g4 : List U32}
    {g6 : List U128} {ct : Whole.State → Prop} (hH : IpLayerTop.HostsOf H c₀ e4 g4 g6)
    {ip : StackIp R MB} {log : List Whole.Ev} {calls : List IpLayerTop.IpEv}
    (hrel : IpLayerTop.IpRelHosts (StackEffect.stackMem R MB) H c₀ e4 g4 g6 ct ip log calls)
    (now : U64) (item : fictionet_layer_link.OwedUp) :
    IpLayerTop.IpArrives (StackEffect.stackMem R MB) H c₀ e4 g4 g6 ct ip log calls now
      (LinkLayerState.queuedNotice item) := by
  cases item with
  | Address r => exact IpLayerTop.notice_address _ H c₀ e4 g4 g6 hH now r hrel
  | Parameters p => exact IpLayerTop.notice_parameters _ H c₀ e4 g4 g6 hH now p hrel
  | Unreachable hop token => exact IpLayerTop.notice_unreachable _ H c₀ e4 g4 g6 now _ hrel
  | Unreachable4 hop => exact IpLayerTop.notice_unreachable _ H c₀ e4 g4 g6 now _ hrel

/-- One queued notice: IP takes it, keeps its clock, and stays related to the
RFC run grown by the notice's events, with the notice's calls. -/
theorem queued_notice_rel {H : Whole.Hosts} {c₀ : Config} {e4 : List Cidr4} {g4 : List U32}
    {g6 : List U128} {ct : Whole.State → Prop} (hH : IpLayerTop.HostsOf H c₀ e4 g4 g6)
    {ip : StackIp R MB} {log : List Whole.Ev} {calls : List IpLayerTop.IpEv}
    (hrel : IpLayerTop.IpRelHosts (StackEffect.stackMem R MB) H c₀ e4 g4 g6 ct ip log calls)
    (now : U64) (item : fictionet_layer_link.OwedUp) :
    ∃ ip' e1 h1, deliver_link_up_notice ip now (LinkLayerState.queuedNotice item) = ok (true, ip') ∧
      ip'.host.now = ip.host.now ∧
      NoticeCalls H log calls (LinkLayerState.queuedNotice item) h1 ∧
      (Whole.wholeAnyIds4 H ipChoices).At ((Whole.wholeAnyIds4 H ipChoices).clock log now) e1 ∧
      Machines.Calls.OnTime (Whole.wholeAnyIds4 H ipChoices) log e1
        ((Whole.wholeAnyIds4 H ipChoices).clock log now) ((Whole.wholeAnyIds4 H ipChoices).clock log now) ∧
      IpLayerTop.IpRelHosts (StackEffect.stackMem R MB) H c₀ e4 g4 g6 ct ip' (log ++ e1) (calls ++ h1) := by
  obtain ⟨c, e6, -, q, hrq⟩ := id hrel
  obtain ⟨ip', del, clock⟩ := deliver_notice_now ip now item hrq.inv
  obtain ⟨a, s', arr, -, rest⟩ := queued_notice_arrives hH hrel now item
  have arr' : Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      (StackEffect.stackMem R MB) ip now (LinkLayerState.queuedNotice item) = ok (a, s') := arr
  have del' := del
  rw [StackEffect.deliver_link_up_notice_eq, arr', bind_ok] at del'
  have done : a = .Done ∧ s' = ip' := by
    cases a <;> simp at del' ⊢
    exact del'
  obtain ⟨rfl, rfl⟩ := done
  rcases rest with ⟨es, rel, at_, onTime, -, -⟩ | ⟨-, -, ctl, es, rel, at_, onTime⟩
  · exact ⟨s', es, _, del, clock, Or.inl rfl, at_, onTime, rel (by intro held; cases held)⟩
  · exact ⟨s', es, _, del, clock, Or.inr ⟨rfl, ctl⟩, at_, onTime, rel⟩

/-- **The drain over IP's relation.** Before both link deadlines, for an IP
related by `IpRelHosts` to the RFC run `log` and the history `calls`, the
drain returns, owes nothing up, keeps the link's owed frames, its due times
and its ND state but the router told, keeps IP's clock, and leaves IP
related to the run grown by the events `es` of the queued notices, in queue
order, then the router report the drain retries when the ring reaches the
ordinary limit with the router untold (`drainRetry`), with the calls `hs`
they add (`NoticeLog`). The configuration the relation tracks evolves with
the notices: an address report or a new router reconfigures IP's IPv6
addresses and gateway and revalidates the ICMP messages it owes.
Restated from `l'.nd = l.nd` and the notices `(ringElems l.owed_up.val l.owed_up_start.val n
32).map queuedNotice`, with the new premise `upward_notices ≤ 32`: a pop from a ring at the
ordinary limit with an untold router queues the router report, which IP then takes after the
queued notices, and changes `router_told` (native test
`a_full_notice_queue_does_not_hide_router_expiry`); without the premise that retry writes past
the 32-place ring and the drain fails (`pull_owed_up_before_due_with_order`). -/
theorem drain_link_up_rel {U : Type} (UpperInst : Upper U)
    (hupper : ∀ u, ∃ u', UpperInst.unblocked u = ok u')
    (hfailed : ∀ u now token, ∃ u', UpperInst.failed_v6 u now token = ok u')
    {H : Whole.Hosts} {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} (hH : IpLayerTop.HostsOf H c₀ e4 g4 g6) :
    ∀ (n : Nat) (l : LinkLayerState.ArrayLink) (ip : StackIp R MB) (upper : U) (now : U64)
      (log : List Whole.Ev) (calls : List IpLayerTop.IpEv),
      IpLayerTop.IpRelHosts (StackEffect.stackMem R MB) H c₀ e4 g4 g6 ct ip log calls →
      l.owed_up_len.val = n → l.owed_up_start.val < 32 →
      l.now.val < l.due.val → now.val < l.due.val → max now.val l.now.val < l.arp_due.val →
      l.upward_notices.val ≤ 32 → l.nd.router_next.val < 2 →
      ∃ l' ip' upper' es hs, Stack.drain_link_up_loop UpperInst l ip upper now false = ok (l', ip', upper') ∧
        l'.owed_up_len = 0#usize ∧ l'.now.val < l'.due.val ∧
        l'.owed_len = l.owed_len ∧ l'.owed = l.owed ∧ l'.owed_start = l.owed_start ∧
        l'.due = l.due ∧ l'.arp_due = l.arp_due ∧ l'.nd = { l.nd with router_told := l'.nd.router_told } ∧
        ip'.host.now = ip.host.now ∧
        NoticeLog H now log calls
          ((LinkLayerState.ringElems l.owed_up.val l.owed_up_start.val n 32 ++ drainRetry l n).map
            LinkLayerState.queuedNotice)
          es hs ∧
        IpLayerTop.IpRelHosts (StackEffect.stackMem R MB) H c₀ e4 g4 g6 ct ip' (log ++ es) (calls ++ hs) := by
  suffices key : ∀ (m n : Nat) (l : LinkLayerState.ArrayLink) (ip : StackIp R MB) (upper : U) (now : U64)
      (log : List Whole.Ev) (calls : List IpLayerTop.IpEv), n + untoldRouter l = m →
      IpLayerTop.IpRelHosts (StackEffect.stackMem R MB) H c₀ e4 g4 g6 ct ip log calls →
      l.owed_up_len.val = n → l.owed_up_start.val < 32 →
      l.now.val < l.due.val → now.val < l.due.val → max now.val l.now.val < l.arp_due.val →
      l.upward_notices.val ≤ 32 → l.nd.router_next.val < 2 →
      ∃ l' ip' upper' es hs, Stack.drain_link_up_loop UpperInst l ip upper now false = ok (l', ip', upper') ∧
        l'.owed_up_len = 0#usize ∧ l'.now.val < l'.due.val ∧
        l'.owed_len = l.owed_len ∧ l'.owed = l.owed ∧ l'.owed_start = l.owed_start ∧
        l'.due = l.due ∧ l'.arp_due = l.arp_due ∧ l'.nd = { l.nd with router_told := l'.nd.router_told } ∧
        ip'.host.now = ip.host.now ∧
        NoticeLog H now log calls
          ((LinkLayerState.ringElems l.owed_up.val l.owed_up_start.val n 32 ++ drainRetry l n).map
            LinkLayerState.queuedNotice)
          es hs ∧
        IpLayerTop.IpRelHosts (StackEffect.stackMem R MB) H c₀ e4 g4 g6 ct ip' (log ++ es) (calls ++ hs) by
    intro n l ip upper now log calls
    exact key _ n l ip upper now log calls rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
  intro n l ip upper now log calls measure hrel hlen hstart hlnow hnow harp hnotices hnext
  cases n with
  | zero =>
    have hzero : l.owed_up_len = 0#usize := by scalar_tac
    refine ⟨l, ip, upper, [], [], drain_link_up_empty_before_due UpperInst l ip upper now hzero hnow
      (by omega), hzero, hlnow, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · rw [drainRetry_zero, LinkLayerState.ringElems_zero]
      show NoticeLog H now log calls [] [] []
      exact ⟨rfl, rfl⟩
    · simpa using hrel
  | succ n =>
    obtain ⟨item, l2, -, hpull, -, hst, hlen2, hclock, harp2, holen, ho, host, hdue, harpEq, hnd, hring, -,
      hcap, huntold⟩ :=
      pull_owed_up_before_due_with_order l now n hlen hstart hlnow hnow harp hnotices hnext
    obtain ⟨delivered, e1, h1, del, clock1, hcalls, at_, onTime, hrel1⟩ := queued_notice_rel hH hrel now item
    let ip1 := { delivered with failed_v6 := 0#u64 }
    let failure := if delivered.failed_v6 = 0#u64 then none else some delivered.failed_v6
    have read : StackEffect.takeResolutionFailure delivered = ok (failure, ip1) :=
      read_notice_failure delivered
    obtain ⟨token, next, read', related⟩ := hrel1.take_failed_v6
    have same : (token, next) = (failure, ip1) := Library.ok_inj (read'.symm.trans read)
    cases same
    let observed : List IpLayerTop.IpEv := failure.toList.map fun token => Machines.Calls.Ev.failedUp token.val
    have afterRead : IpLayerTop.IpRelHosts (StackEffect.stackMem R MB) H c₀ e4 g4 g6 ct
        ip1 (log ++ e1) (calls ++ (h1 ++ observed)) := by
      simpa only [observed, List.append_assoc] using related
    obtain ⟨informed, upper1, handed, told⟩ := dispatch_notice UpperInst hupper hfailed upper now failure
    have step := StackEffect.drain_link_up_loop_step_up_notice UpperInst l l2 ip delivered ip1
      upper informed upper1 now failure _ hpull del read handed told
    obtain ⟨l', ip', upper', es', hs', run, hup, hnow', holen', ho', host', hdue', harp', hnd', clock',
      hlog, hrel'⟩ :=
      ih (n + (retried l).length + untoldRouter l2) (by omega) (n + (retried l).length) l2 ip1 upper1 now
        (log ++ e1) (calls ++ (h1 ++ observed)) rfl afterRead hlen2 hst hclock (by rw [hdue]; exact hnow)
        (by have later := harp2; rw [harpEq] at later ⊢; omega) (by rw [hcap]; exact hnotices) (by rw [hnd]; exact hnext)
    have nd : l'.nd = { l.nd with router_told := l'.nd.router_told } := by
      rw [hnd', hnd]
    refine ⟨l', ip', upper', e1 ++ es', (h1 ++ observed) ++ hs', step.trans run, hup, hnow', holen'.trans holen,
      ho'.trans ho, host'.trans host, hdue'.trans hdue, harp'.trans harpEq, nd,
      clock'.trans clock1, ?_, ?_⟩
    · rw [hlen2] at hring
      rw [← drainRetry_step hlen hcap hnd huntold, ← List.append_assoc, hring, List.cons_append,
        List.map_cons]
      exact ⟨e1, h1, failure, es', hs', rfl, rfl, hcalls, at_, onTime, hlog⟩
    · simpa only [List.append_assoc] using hrel'

/-- `drain_link_up_rel` for a link the link's invariant holds of: the
invariant bounds the ordinary notice limit (`upward_notices_le_of_inv`). -/
theorem drain_link_up_rel_of_inv {U : Type} (UpperInst : Upper U)
    (hupper : ∀ u, ∃ u', UpperInst.unblocked u = ok u')
    (hfailed : ∀ u now token, ∃ u', UpperInst.failed_v6 u now token = ok u')
    {H : Whole.Hosts} {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} (hH : IpLayerTop.HostsOf H c₀ e4 g4 g6)
    (n : Nat) (l : LinkLayerState.ArrayLink) (ip : StackIp R MB) (upper : U) (now : U64)
    (log : List Whole.Ev) (calls : List IpLayerTop.IpEv)
    (hrel : IpLayerTop.IpRelHosts (StackEffect.stackMem R MB) H c₀ e4 g4 g6 ct ip log calls)
    (hlen : l.owed_up_len.val = n) (hstart : l.owed_up_start.val < 32)
    (hlnow : l.now.val < l.due.val) (hnow : now.val < l.due.val)
    (harp : max now.val l.now.val < l.arp_due.val) (hlink : LinkInvOf l) :
    ∃ l' ip' upper' es hs, Stack.drain_link_up_loop UpperInst l ip upper now false = ok (l', ip', upper') ∧
      l'.owed_up_len = 0#usize ∧ l'.now.val < l'.due.val ∧
      l'.owed_len = l.owed_len ∧ l'.owed = l.owed ∧ l'.owed_start = l.owed_start ∧
      l'.due = l.due ∧ l'.arp_due = l.arp_due ∧ l'.nd = { l.nd with router_told := l'.nd.router_told } ∧
      ip'.host.now = ip.host.now ∧
      NoticeLog H now log calls
        ((LinkLayerState.ringElems l.owed_up.val l.owed_up_start.val n 32 ++ drainRetry l n).map
          LinkLayerState.queuedNotice)
        es hs ∧
      IpLayerTop.IpRelHosts (StackEffect.stackMem R MB) H c₀ e4 g4 g6 ct ip' (log ++ es) (calls ++ hs) :=
  drain_link_up_rel UpperInst hupper hfailed hH n l ip upper now log calls hrel hlen hstart hlnow hnow harp
    (upward_notices_le_of_inv hlink) (router_next_lt_of_inv hlink)

end StackDifftest
