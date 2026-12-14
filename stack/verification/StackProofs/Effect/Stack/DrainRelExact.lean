import StackProofs.Effect.Stack.DrainPull
import StackProofs.Effect.Stack.DrainNoticeKinds
import StackProofs.Lemmas.LinkNotices
import IpLayer.Top.Rfc.NoticeDoneLink

/-! # The link drain, notice by notice, with IP's exact answers

IP proves exactly what a link notice does when the notice leaves its IPv6
addresses and router as they are (`IpLayerTop.notice_unreachable_done`,
`notice_parameters_same_done`): IP answers `Done`, the RFC host takes the one
event the notice names, and its state changes only in the owed messages to
an unreachable hop or in the IPv6 link MTU.

`drain_link_up_rel_exact`: before both link deadlines, when every notice the
drain hands IP is such a notice (`KeepsSix`), the drain hands them in queue
order, IP answers each `Done` with the notice handed below, the RFC run
grows by exactly their events, and IP stays related to the RFC state whose
owed messages are those to no unreachable hop of the notices and whose IPv6
link MTU is the notices' (the conclusions of the old
`drain_link_up_filter_before_due`, over the RFC state the relation names).
For an address report or a parameter notice naming a new router, IP
reconfigures its IPv6 addresses and gateway (`Ip.apply6`);
`drain_link_up_rel_exact_all` (`DrainRelExactAll.lean`) states the drain
exactly for every notice, those included. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerHost

set_option autoImplicit false

namespace StackDifftest

variable {R MB : Usize}

/-- The RFC event IP's exact theorems name for a queued notice that keeps
IP's IPv6 addresses and router. -/
def NoticeEv : fictionet_layer_link.OwedUp → Whole.Ev → Prop
  | .Unreachable hop _, ev => ev = .linkUnreachable (RfcFormIpReading.ipAddrOf (.V6 (core.num.U128.to_be_bytes hop)))
  | .Unreachable4 hop, ev => ev = .linkUnreachable (RfcFormIpReading.ipAddrOf (.V4 (core.num.U32.to_be_bytes hop)))
  | .Parameters p, ev => ev = .linkMtu (RfcFormIpReading.ipLinkParametersOf p)
  | .Address _, _ => False

/-- The calls IP's history gains when it takes a queued notice: the notice
handed below and IP's answer `Done`. -/
def noticeCalls (item : fictionet_layer_link.OwedUp) : List IpLayerTop.IpEv :=
  .below (LinkLayerState.queuedNotice item) :: Machines.Calls.answer .Done

/-- The RFC events `es` and the calls `hs` the notices `items`, handed to IP
in order at `now`, add to the log `log`: each notice adds the one event IP's
exact theorem names, at the call's clock and on time, and the notice handed
below with `Done`, after those of the notices before it. -/
def ExactLog (H : Whole.Hosts) (now : U64) :
    List Whole.Ev → List fictionet_layer_link.OwedUp → List Whole.Ev → List IpLayerTop.IpEv → Prop
  | _, [], es, hs => es = [] ∧ hs = []
  | log, item :: items, es, hs => ∃ ev, ∃ failure : Option U64, ∃ es' hs',
      let observed : List IpLayerTop.IpEv := failure.toList.map fun token => Machines.Calls.Ev.failedUp token.val
      es = ev :: es' ∧ hs = (noticeCalls item ++ observed) ++ hs' ∧
      NoticeEv item ev ∧
      (Whole.whole H ipChoices).At ((Whole.whole H ipChoices).clock log now) [ev] ∧
      Machines.Calls.OnTime (Whole.whole H ipChoices) log [ev]
        ((Whole.whole H ipChoices).clock log now) ((Whole.whole H ipChoices).clock log now) ∧
      ExactLog H now (log ++ [ev]) items es' hs'

/-- IP's relation at a named RFC state, under the configuration `c` and the
IPv6 addresses `e6`. -/
abbrev IpAt (H : Whole.Hosts) (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32)
    (g6 : List U128) (ct : Whole.State → Prop) (ip : StackIp R MB) (log : List Whole.Ev)
    (calls : List IpLayerTop.IpEv) (q : Whole.State) : Prop :=
  IpLayerTop.IpRelAt (StackEffect.stackMem R MB) H c e4 e6 g4 g6 ct
    (IpLayerV6.V6ZeroStored (protocolConfig6 (IpLayerHost.hostOf c e4 e6 g4 g6))) ip log calls q

/-- One queued notice that keeps IP's IPv6 addresses and router: IP takes it
(`Done`), keeps its clock and its IPv6 table, the RFC host takes exactly the
notice's event, and IP is related to the RFC state with the notice's owed
messages dropped and its IPv6 link MTU. -/
theorem queued_notice_exact {H : Whole.Hosts} (timed : IpLayerRuns.Timed H) {c : Config}
    {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {ct : Whole.State → Prop}
    {ip : StackIp R MB} {log : List Whole.Ev} {calls : List IpLayerTop.IpEv} {q : Whole.State}
    (hrq : IpAt H c e4 e6 g4 g6 ct ip log calls q) (now : U64) (item : fictionet_layer_link.OwedUp)
    (keeps : KeepsSix ip.host.six.router item) :
    ∃ ip' ev, deliver_link_up_notice ip now (LinkLayerState.queuedNotice item) = ok (true, ip') ∧
      ip'.host.now = ip.host.now ∧ ip'.host.six = ip.host.six ∧ NoticeEv item ev ∧
      (Whole.whole H ipChoices).At ((Whole.whole H ipChoices).clock log now) [ev] ∧
      Machines.Calls.OnTime (Whole.whole H ipChoices) log [ev]
        ((Whole.whole H ipChoices).clock log now) ((Whole.whole H ipChoices).clock log now) ∧
      IpAt H c e4 e6 g4 g6 ct ip' (log ++ [ev]) (calls ++ noticeCalls item)
        { q with
          owed := q.owed.filter (keepQueuedNotice item)
          linkMtu6 := queuedLinkMtu c.mtu.val q.linkMtu6 item } := by
  have deliver : ∀ (b : fictionet_interface_packets.ToIp (Slice U8)) (ip' : StackIp R MB),
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
        (StackEffect.stackMem R MB)).arrive ip now b = ok (.Done, ip') →
      deliver_link_up_notice ip now b = ok (true, ip') := by
    intro b ip' arr
    have arr' : Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
        (StackEffect.stackMem R MB) ip now b = ok (.Done, ip') := arr
    rw [StackEffect.deliver_link_up_notice_eq, arr', bind_ok]
    rfl
  cases item with
  | Address r => exact keeps.elim
  | Parameters p =>
    have hsame : p.router = ip.host.six.router := keeps
    obtain ⟨ip', d, shape, -, -⟩ :=
      IpLayerTop.notice_parameters_same_done (StackEffect.stackMem R MB) H timed hrq now p hsame
    have hq : ({ q with
        owed := q.owed.filter (keepQueuedNotice (.Parameters p))
        linkMtu6 := queuedLinkMtu c.mtu.val q.linkMtu6 (.Parameters p) } : Whole.State) =
        { q with linkMtu6 := linkMtuAfter c.mtu.val q.linkMtu6 (RfcFormIpReading.ipLinkParametersOf p) } := by
      simp [keepQueuedNotice, queuedLinkMtu]
    refine ⟨ip', _, deliver _ ip' d.arrive, by rw [shape], by rw [shape], rfl, d.at_, d.onTime, ?_⟩
    rw [hq]
    exact d.rel
  | Unreachable hop token =>
    obtain ⟨ip', d, shape⟩ :=
      IpLayerTop.notice_unreachable_done (StackEffect.stackMem R MB) H timed hrq now
        { next_hop := .V6 (core.num.U128.to_be_bytes hop), resolution := token, packet := fictionet_layer_link.EMPTY_PACKET.to_slice }
    refine ⟨ip', _, deliver _ ip' d.arrive, by rw [shape], by rw [shape], rfl, d.at_, d.onTime, ?_⟩
    exact d.rel
  | Unreachable4 hop =>
    obtain ⟨ip', d, shape⟩ :=
      IpLayerTop.notice_unreachable_done (StackEffect.stackMem R MB) H timed hrq now
        { next_hop := .V4 (core.num.U32.to_be_bytes hop), resolution := 0#u64, packet := fictionet_layer_link.EMPTY_PACKET.to_slice }
    refine ⟨ip', _, deliver _ ip' d.arrive, by rw [shape], by rw [shape], rfl, d.at_, d.onTime, ?_⟩
    exact d.rel

/-- The owed messages a list of notices keeps, and the IPv6 link MTU after
them. -/
def keepAll (items : List fictionet_layer_link.OwedUp) (entry : StackBoundary.Frame) : Bool :=
  items.all fun item => keepQueuedNotice item entry

/-- The RFC state after the notices `items` taken exactly, from `q`. -/
def afterNotices (mtu : Nat) (q : Whole.State) (items : List fictionet_layer_link.OwedUp) : Whole.State :=
  { q with
    owed := q.owed.filter (keepAll items)
    linkMtu6 := items.foldl (queuedLinkMtu mtu) q.linkMtu6 }

theorem afterNotices_nil (mtu : Nat) (q : Whole.State) : afterNotices mtu q [] = q := by
  have keep : keepAll [] = fun _ => true := by
    funext entry
    simp [keepAll]
  simp [afterNotices, keep]

theorem afterNotices_cons (mtu : Nat) (q : Whole.State) (item : fictionet_layer_link.OwedUp)
    (items : List fictionet_layer_link.OwedUp) :
    afterNotices mtu
        { q with
          owed := q.owed.filter (keepQueuedNotice item)
          linkMtu6 := queuedLinkMtu mtu q.linkMtu6 item } items =
      afterNotices mtu q (item :: items) := by
  simp only [afterNotices, keepAll, List.foldl_cons, List.filter_filter]
  congr 2
  funext entry
  exact Bool.and_comm _ _

/-- **The drain with IP's exact answers.** Before both link deadlines, for
an IP related at the RFC state `q` under the configuration `c` and IPv6
addresses `e6`, when every notice the drain hands IP (the queued ones in
order, then the router report it may retry, `drainRetry`) keeps IP's IPv6
addresses and router (`KeepsSix`): the drain returns, owes nothing up, keeps
the link's owed frames, its due times and its ND state but the router told,
keeps IP's clock and IPv6 table, IP answers each notice `Done` and the RFC
run grows by exactly their events (`ExactLog`), and IP stays related to the
RFC state whose owed messages are those to no unreachable hop of the
notices and whose IPv6 link MTU is the notices' (`afterNotices`). -/
theorem drain_link_up_rel_exact {U : Type} (UpperInst : Upper U)
    (hupper : ∀ u, ∃ u', UpperInst.unblocked u = ok u')
    (hfailed : ∀ u now token, ∃ u', UpperInst.failed_v6 u now token = ok u')
    {H : Whole.Hosts} (timed : IpLayerRuns.Timed H) {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128} {ct : Whole.State → Prop} :
    ∀ (n : Nat) (l : LinkLayerState.ArrayLink) (ip : StackIp R MB) (upper : U) (now : U64)
      (log : List Whole.Ev) (calls : List IpLayerTop.IpEv) (q : Whole.State),
      IpAt H c e4 e6 g4 g6 ct ip log calls q →
      l.owed_up_len.val = n → l.owed_up_start.val < 32 →
      l.now.val < l.due.val → now.val < l.due.val → max now.val l.now.val < l.arp_due.val →
      l.upward_notices.val ≤ 32 → l.nd.router_next.val < 2 →
      (∀ item ∈ LinkLayerState.ringElems l.owed_up.val l.owed_up_start.val n 32 ++ drainRetry l n,
        KeepsSix ip.host.six.router item) →
      ∃ l' ip' upper' es hs, Stack.drain_link_up_loop UpperInst l ip upper now false = ok (l', ip', upper') ∧
        l'.owed_up_len = 0#usize ∧ l'.now.val < l'.due.val ∧
        l'.owed_len = l.owed_len ∧ l'.owed = l.owed ∧ l'.owed_start = l.owed_start ∧
        l'.due = l.due ∧ l'.arp_due = l.arp_due ∧ l'.nd = { l.nd with router_told := l'.nd.router_told } ∧
        ip'.host.now = ip.host.now ∧ ip'.host.six = ip.host.six ∧
        ExactLog H now log
          (LinkLayerState.ringElems l.owed_up.val l.owed_up_start.val n 32 ++ drainRetry l n) es hs ∧
        IpAt H c e4 e6 g4 g6 ct ip' (log ++ es) (calls ++ hs)
          (afterNotices c.mtu.val q
            (LinkLayerState.ringElems l.owed_up.val l.owed_up_start.val n 32 ++ drainRetry l n)) := by
  suffices key : ∀ (m n : Nat) (l : LinkLayerState.ArrayLink) (ip : StackIp R MB) (upper : U) (now : U64)
      (log : List Whole.Ev) (calls : List IpLayerTop.IpEv) (q : Whole.State), n + untoldRouter l = m →
      IpAt H c e4 e6 g4 g6 ct ip log calls q →
      l.owed_up_len.val = n → l.owed_up_start.val < 32 →
      l.now.val < l.due.val → now.val < l.due.val → max now.val l.now.val < l.arp_due.val →
      l.upward_notices.val ≤ 32 → l.nd.router_next.val < 2 →
      (∀ item ∈ LinkLayerState.ringElems l.owed_up.val l.owed_up_start.val n 32 ++ drainRetry l n,
        KeepsSix ip.host.six.router item) →
      ∃ l' ip' upper' es hs, Stack.drain_link_up_loop UpperInst l ip upper now false = ok (l', ip', upper') ∧
        l'.owed_up_len = 0#usize ∧ l'.now.val < l'.due.val ∧
        l'.owed_len = l.owed_len ∧ l'.owed = l.owed ∧ l'.owed_start = l.owed_start ∧
        l'.due = l.due ∧ l'.arp_due = l.arp_due ∧ l'.nd = { l.nd with router_told := l'.nd.router_told } ∧
        ip'.host.now = ip.host.now ∧ ip'.host.six = ip.host.six ∧
        ExactLog H now log
          (LinkLayerState.ringElems l.owed_up.val l.owed_up_start.val n 32 ++ drainRetry l n) es hs ∧
        IpAt H c e4 e6 g4 g6 ct ip' (log ++ es) (calls ++ hs)
          (afterNotices c.mtu.val q
            (LinkLayerState.ringElems l.owed_up.val l.owed_up_start.val n 32 ++ drainRetry l n)) by
    intro n l ip upper now log calls q
    exact key _ n l ip upper now log calls q rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
  intro n l ip upper now log calls q measure hrel hlen hstart hlnow hnow harp hnotices hnext hkeeps
  cases n with
  | zero =>
    have hzero : l.owed_up_len = 0#usize := by scalar_tac
    refine ⟨l, ip, upper, [], [], drain_link_up_empty_before_due UpperInst l ip upper now hzero hnow
      (by omega), hzero, hlnow, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · rw [drainRetry_zero, LinkLayerState.ringElems_zero]
      exact ⟨rfl, rfl⟩
    · rw [drainRetry_zero, LinkLayerState.ringElems_zero, List.nil_append, afterNotices_nil]
      simpa using hrel
  | succ n =>
    obtain ⟨item, l2, -, hpull, -, hst, hlen2, hclock, harp2, holen, ho, host, hdue, harpEq, hnd, hring, -,
      hcap, huntold⟩ :=
      pull_owed_up_before_due_with_order l now n hlen hstart hlnow hnow harp hnotices hnext
    have hlist : LinkLayerState.ringElems l.owed_up.val l.owed_up_start.val (n + 1) 32 ++ drainRetry l (n + 1) =
        item :: (LinkLayerState.ringElems l2.owed_up.val l2.owed_up_start.val (n + (retried l).length) 32 ++
          drainRetry l2 (n + (retried l).length)) := by
      rw [hlen2] at hring
      rw [← drainRetry_step hlen hcap hnd huntold, ← List.append_assoc, hring, List.cons_append]
    rw [hlist] at hkeeps ⊢
    obtain ⟨delivered, ev, del, clock1, six1, hev, at_, onTime, hrel1⟩ :=
      queued_notice_exact timed hrel now item (hkeeps item List.mem_cons_self)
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
    obtain ⟨l', ip', upper', es', hs', run, hup, hnow', holen', ho', host', hdue', harp', hnd', clock',
      six', hlog, hrel'⟩ :=
      ih (n + (retried l).length + untoldRouter l2) (by omega) (n + (retried l).length) l2 ip1 upper1 now
        (log ++ [ev]) (calls ++ (noticeCalls item ++ observed)) _ rfl afterRead' hlen2 hst hclock (by rw [hdue]; exact hnow)
        (by have later := harp2; rw [harpEq] at later ⊢; omega) (by rw [hcap]; exact hnotices) (by rw [hnd]; exact hnext)
        (fun x hx => by rw [six1]; exact hkeeps x (List.mem_cons_of_mem _ hx))
    have nd : l'.nd = { l.nd with router_told := l'.nd.router_told } := by
      rw [hnd', hnd]
    refine ⟨l', ip', upper', ev :: es', (noticeCalls item ++ observed) ++ hs', step.trans run, hup, hnow',
      holen'.trans holen, ho'.trans ho, host'.trans host, hdue'.trans hdue, harp'.trans harpEq, nd,
      clock'.trans clock1, six'.trans six1, ⟨ev, failure, es', hs', rfl, rfl, hev, at_, onTime, hlog⟩, ?_⟩
    rw [← afterNotices_cons]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hrel'

/-- The filter `afterNotices` applies keeps the order of the owed messages:
a first message kept stays first. -/
theorem afterNotices_head (items : List fictionet_layer_link.OwedUp) (owed : List StackBoundary.Frame)
    (entry : StackBoundary.Frame) (rest : List StackBoundary.Frame) (he : owed = entry :: rest)
    (hk : keepAll items entry = true) :
    owed.filter (keepAll items) = entry :: rest.filter (keepAll items) := by
  rw [he]
  simp only [List.filter_cons, hk, ↓reduceIte]

/-- `drain_link_up_rel_exact` for a link the link's invariant holds of: the
invariant bounds the ordinary notice limit (`upward_notices_le_of_inv`). -/
theorem drain_link_up_rel_exact_of_inv {U : Type} (UpperInst : Upper U)
    (hupper : ∀ u, ∃ u', UpperInst.unblocked u = ok u')
    (hfailed : ∀ u now token, ∃ u', UpperInst.failed_v6 u now token = ok u')
    {H : Whole.Hosts} (timed : IpLayerRuns.Timed H) {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128} {ct : Whole.State → Prop}
    (n : Nat) (l : LinkLayerState.ArrayLink) (ip : StackIp R MB) (upper : U) (now : U64)
    (log : List Whole.Ev) (calls : List IpLayerTop.IpEv) (q : Whole.State)
    (hrel : IpAt H c e4 e6 g4 g6 ct ip log calls q)
    (hlen : l.owed_up_len.val = n) (hstart : l.owed_up_start.val < 32)
    (hlnow : l.now.val < l.due.val) (hnow : now.val < l.due.val)
    (harp : max now.val l.now.val < l.arp_due.val) (hlink : LinkInvOf l)
    (hkeeps : ∀ item ∈ LinkLayerState.ringElems l.owed_up.val l.owed_up_start.val n 32 ++ drainRetry l n,
      KeepsSix ip.host.six.router item) :
    ∃ l' ip' upper' es hs, Stack.drain_link_up_loop UpperInst l ip upper now false = ok (l', ip', upper') ∧
      l'.owed_up_len = 0#usize ∧ l'.now.val < l'.due.val ∧
      l'.owed_len = l.owed_len ∧ l'.owed = l.owed ∧ l'.owed_start = l.owed_start ∧
      l'.due = l.due ∧ l'.arp_due = l.arp_due ∧ l'.nd = { l.nd with router_told := l'.nd.router_told } ∧
      ip'.host.now = ip.host.now ∧ ip'.host.six = ip.host.six ∧
      ExactLog H now log
        (LinkLayerState.ringElems l.owed_up.val l.owed_up_start.val n 32 ++ drainRetry l n) es hs ∧
      IpAt H c e4 e6 g4 g6 ct ip' (log ++ es) (calls ++ hs)
        (afterNotices c.mtu.val q
          (LinkLayerState.ringElems l.owed_up.val l.owed_up_start.val n 32 ++ drainRetry l n)) :=
  drain_link_up_rel_exact UpperInst hupper hfailed timed n l ip upper now log calls q hrel hlen hstart hlnow hnow harp
    (upward_notices_le_of_inv hlink) (router_next_lt_of_inv hlink) hkeeps

end StackDifftest
