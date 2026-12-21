import StackProofs.Top.Glue.PollTcpEgressConcreteCache
import StackProofs.Top.Glue.PollLowerStepReplay
import LinkLayer.Lemmas.NoHangs.PrepareNone
import LinkLayer.Lemmas.NoHangs.RestTimers
import LinkLayer.Top.Deps.Wrap
import IpLayer.Top.LaterClock

/-! Fixed-point conditions for the native Link/IP prepare at a poll tick. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackDriven.Prepare (chainPrepare ipLayer linkTakes)
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem link_advance_eq_self
    {link : StackDriven.LinkState} {tick : U64} (clock : (Machines.callNow tick).val ≤ link.now.val) :
    fictionet_layer_link.Link.advance linkMem link tick = ok link := by
  rw [LinkEffect.advance_eq]
  unfold LinkEffect.advancedLink LinkEffect.advancedNow
  have notLater : ¬ (Machines.callNow tick > link.now) := fun later => Nat.not_lt_of_ge clock later
  simp [notLater]

/-- Link can be quiet with its ARP timer due if the native deferral still
applies at the settled clock. -/
private theorem link_prepare_none_of_settled_clock
    {link : StackDriven.LinkState} {tick : U64}
    (clock : (Machines.callNow tick).val ≤ link.now.val)
    (ndFuture : link.now < link.due)
    (empty : link.owed_len = 0#usize)
    (arpQuiet : link.now < link.arp_due ∨ fictionet_layer_link.Link.deferred_now linkMem link = ok true) :
    linkTakes.LayerInst.prepare link tick = ok (none, link) := by
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
    linkMem link tick = ok (none, link)
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
  rw [link_advance_eq_self clock, Std.bind_ok, ite_eq_right (not_le_of_gt ndFuture), Std.bind_ok]
  have noOwed : ¬ (0#usize < link.owed_len) := by rw [empty]; exact lt_irrefl _
  rw [ite_eq_right noOwed, Std.bind_ok, ite_eq_left empty, ite_eq_right (not_le_of_gt ndFuture)]
  rcases arpQuiet with arpFuture | deferred
  · rw [ite_eq_left arpFuture]
  · split
    · rfl
    · simp only [deferred, bind_ok, ↓reduceIte]

/-- Link can be quiet with its ARP timer due if the native deferral still
applies at the settled clock. -/
theorem link_prepare_none_of_settled
    {link : StackDriven.LinkState} {tick : U64}
    (clock : link.now = Machines.callNow tick)
    (ndFuture : link.now < link.due)
    (empty : link.owed_len = 0#usize)
    (arpQuiet : link.now < link.arp_due ∨ fictionet_layer_link.Link.deferred_now linkMem link = ok true) :
    linkTakes.LayerInst.prepare link tick = ok (none, link) :=
  link_prepare_none_of_settled_clock (by rw [clock]) ndFuture empty arpQuiet

/-- An actual Link idle result with both deadlines still ahead and no owed
frame is unchanged by the next prepare at the same tick. -/
theorem link_prepare_none_after_idle_of_future_deadlines
    {before link : StackDriven.LinkState} {tick : U64}
    (idle : linkTakes.LayerInst.prepare before tick = ok (none, link))
    (ndFuture : link.now < link.due)
    (arpFuture : link.now < link.arp_due)
    (empty : link.owed_len = 0#usize) :
    linkTakes.LayerInst.prepare link tick = ok (none, link) :=
  link_prepare_none_of_settled_clock
    (by rw [Machines.callNow_val]; exact LinkLayerTop.prepare_now_ge idle)
    ndFuture empty (Or.inl arpFuture)

/-- An undeferred Link idle followed by an empty upward pull gives the
timer and queue conditions from the native progress proof. -/
theorem link_prepare_none_after_empty_pull
    {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}
    {before link pulled : StackDriven.LinkState} {tick : U64}
    (inv : LinkLayerState.StateInv c before q)
    (solicit : LinkLayerWakeProgress.SolicitAtInv before)
    (idle : linkTakes.LayerInst.prepare before tick = ok (none, link))
    (pull : linkTakes.pull link tick = ok (.Nothing, pulled))
    (clockBound : link.now.val < U64.max / 2)
    (undeferred : LinkEffect.deferredAt link.deferred link.now = false) :
    linkTakes.LayerInst.prepare link tick = ok (none, link) := by
  obtain ⟨⟨_, kept⟩, clock, _⟩ := LinkNoHangs.prepare_none_read inv solicit idle
  have clockValue : link.now.val = max before.now.val (min tick.val (U64.max - 1)) := by
    rw [clock, LinkEffect.advancedNow_val, max_comm]
  have upEmpty := LinkLayerNdCore.owed_up_zero_of_pull_nothing kept (LinkLayerTop.prepare_now_ge idle) pull
  obtain ⟨empty, arpFuture, ndFuture⟩ :=
    LinkNoHangs.rest_timers_after inv solicit idle pull upEmpty clockValue clockBound undeferred
  exact link_prepare_none_after_idle_of_future_deadlines idle ndFuture arpFuture empty

/-- A native idle prepare reaches this tick. If ND is still early and any
owed frames are unchanged by pruning, a current deferral keeps the entire
returned state fixed, including an owed queue that is still nonempty. -/
theorem link_prepare_none_after_idle_of_deferral
    {before link : StackDriven.LinkState} {tick : U64}
    (idle : linkTakes.LayerInst.prepare before tick = ok (none, link))
    (ndFuture : link.now < link.due)
    (deferred : link.deferred = .At link.now)
    (pruned : 0#usize < link.owed_len →
      fictionet_layer_link.discovery.Link.prune_owed linkMem link link.now = ok link) :
    linkTakes.LayerInst.prepare link tick = ok (none, link) := by
  have nowLe : (Machines.callNow tick).val ≤ link.now.val := by
    rw [Machines.callNow_val]
    exact LinkLayerTop.prepare_now_ge idle
  have early : ¬ (link.now ≥ link.due) := not_le_of_gt ndFuture
  have held : LinkEffect.deferredAt link.deferred link.now = true :=
    LinkEffect.deferredAt_true.mpr deferred
  have prune : LinkEffect.PreparePrune linkMem link link.now link := by
    by_cases owed : 0#usize < link.owed_len
    · exact .owed owed (pruned owed)
    · exact .empty owed
  have settled : LinkEffect.PrepareSettle linkMem link tick link link link :=
    ⟨link_advance_eq_self nowLe, .early early, prune⟩
  apply (LinkEffect.prepare_effect linkMem link tick none link).mpr
  by_cases empty : link.owed_len = 0#usize
  · exact .held settled held (.idle empty early)
  · exact .held settled held (.owed empty)

/-- On a native Link invariant, freshness of the retained owed frames
discharges the early-timer pruning condition. -/
theorem link_prune_owed_eq_self_of_fresh
    {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}
    {link : StackDriven.LinkState}
    (inv : LinkLayerState.StateInv c link q)
    (ndFuture : link.now < link.due)
    (fresh : LinkLayerNdCore.AnycastOwedFresh link) :
    fictionet_layer_link.discovery.Link.prune_owed linkMem link link.now = ok link := by
  obtain ⟨_, _, _, post⟩ := LinkLayerNdCore.expire_anycast_owed_spec inv
  rw [LinkEffect.prune_owed_eq, ite_eq_right (not_le_of_gt ndFuture), Std.bind_ok,
    post.run, post.kept (Or.inl fresh)]

/-- A returned ICMP head can be quiet because it is absent or because
the exact native deferral still applies to that head. -/
inductive IpPrepareQuietHead (ip : StackDriven.IpState R MB) (eff : U64) : Prop
  | empty (read : icmp.Icmp.front (ipMem R MB) ip.host.icmp = ok none)
  | deferred {head : layer.Header (fictionet_interface_packets.Frame U32)}
      (read : icmp.Icmp.front (ipMem R MB) ip.host.icmp = ok (some head))
      (retry : ip.retry = none) (now : ip.deferred_at = eff)
  | retry {head : layer.Header (fictionet_interface_packets.Frame U32)} {hop : addresses.Address}
      {retryKind : layer.Retry}
      (read : icmp.Icmp.front (ipMem R MB) ip.host.icmp = ok (some head))
      (pending : ip.retry = some (hop, retryKind))
      (same : icmp.same_hop hop head.requested.next_hop = ok true)
      (waiting : retryKind = .OnLowerProgress ∨ ∃ due, retryKind = .At due ∧ eff < due)

/-- IP preparation is already settled at this tick. Static routes may be
installed and the ordered ICMP queue may have a deferred head. -/
structure IpPrepareQuietAt (ip : StackDriven.IpState R MB) (tick : U64) : Prop where
  wantFuture : ip.host.want_wake = core.num.U64.MAX ∨
    (Machines.callNow tick < ip.host.want_wake ∧ ip.host.now < ip.host.want_wake)
  routeClock : (ip.host.routes4_len ||| ip.host.routes6_len) ≠ 0#usize →
    Host.set_now (ipMem R MB) ip.host (Machines.callNow tick) = ok ip.host
  identFuture : ip.host.ident4_wake = 0#u64 ∨
    (Machines.callNow tick < ip.host.ident4_wake ∧ ip.host.now < ip.host.ident4_wake)
  pathClock : Host.path_mtu_clock (ipMem R MB) ip.host (Machines.callNow tick) = ok ip.host
  owedSettled : ip.host.icmp.len ≠ 0#usize →
    Host.settle_owed (ipMem R MB) ip.host (Machines.callNow tick) = ok ip.host
  reassemblyFuture : ip.reasm.earliest = core.num.U64.MAX ∨
    (Machines.callNow tick < ip.reasm.earliest ∧ ip.host.now < ip.reasm.earliest)
  head : IpPrepareQuietHead ip (core.cmp.impls.OrdU64.max (Machines.callNow tick) ip.host.now)

/-- At an already settled host clock, route-cache readback and path-MTU
aging leave the host in place. -/
theorem IpPrepareQuietAt.of_settled_clock {ip : StackDriven.IpState R MB} {tick : U64}
    (clock : ip.host.now = Machines.callNow tick)
    (cached4 : ip.host.now < ip.host.last4_until) (cached6 : ip.host.now < ip.host.last6_until)
    (want : ip.host.want_wake = core.num.U64.MAX ∨ ip.host.now < ip.host.want_wake)
    (ident : ip.host.ident4_wake = 0#u64 ∨ ip.host.now < ip.host.ident4_wake)
    (owed : ip.host.icmp.len ≠ 0#usize →
      Host.settle_owed (ipMem R MB) ip.host (Machines.callNow tick) = ok ip.host)
    (reasm : ip.reasm.earliest = core.num.U64.MAX ∨ ip.host.now < ip.reasm.earliest)
    (head : IpPrepareQuietHead ip ip.host.now) : IpPrepareQuietAt ip tick := by
  have clamped : Machines.callNow ip.host.now = ip.host.now := by
    rw [clock]
    apply UScalar.eq_of_val_eq
    simp only [Machines.callNow_val, min_assoc, min_self]
  have routeClock : Host.set_now (ipMem R MB) ip.host ip.host.now = ok ip.host := by
    unfold Host.set_now
    rw [Machines.call_time_eq, clamped, Std.bind_ok, IpLayerHost.later_clock_of_le (le_refl _), Std.bind_ok]
    simp only [not_le_of_gt cached4, not_le_of_gt cached6, ↓reduceIte, bind_ok, uncurry_apply_pair]
  have pathClock : Host.path_mtu_clock (ipMem R MB) ip.host ip.host.now = ok ip.host := by
    rw [IpLayerPmtu.path_mtu_clock_eq]
    split
    · unfold Host.tick
      rw [Machines.call_time_eq, clamped, Std.bind_ok]
      simp
    · rfl
  refine ⟨?_, fun _ => clock ▸ routeClock, ?_, clock ▸ pathClock, owed, ?_, ?_⟩
  · rw [← clock]
    exact want.imp_right fun future => ⟨future, future⟩
  · rw [← clock]
    exact ident.imp_right fun future => ⟨future, future⟩
  · rw [← clock]
    exact reasm.imp_right fun future => ⟨future, future⟩
  · rw [← clock]
    have same : core.cmp.impls.OrdU64.max ip.host.now ip.host.now = ip.host.now := by
      apply UScalar.eq_of_val_eq
      simp only [core.cmp.impls.OrdU64.max_val, max_self]
    rw [same]
    exact head

/-- The full native IP prepare is a fixed point under its actual settled
conditions, even when the broad scheduler drain check is enabled. -/
theorem IpPrepareQuietAt.prepare_none {ip : StackDriven.IpState R MB} {tick : U64}
    (quiet : IpPrepareQuietAt ip tick) :
    (ipLayer R MB).prepare ip tick = ok (none, ip) := by
  let now := Machines.callNow tick
  have want :
      (if ip.host.want_wake != core.num.U64.MAX then do
        let eff ← if now > ip.host.now then ok now else ok ip.host.now
        if ip.host.want_wake = 0#u64 then
          let limit ← core.num.U64.MAX - 1#u64
          if eff < limit then eff + 1#u64 else ok limit
        else if ip.host.want_wake ≤ eff then ok core.num.U64.MAX else ok ip.host.want_wake
      else ok ip.host.want_wake) = ok ip.host.want_wake := by
    rcases quiet.wantFuture with max | ⟨afterTick, afterHost⟩
    · simp [max]
    · by_cases max : ip.host.want_wake = core.num.U64.MAX
      · simp [max]
      · have nonzero : ip.host.want_wake ≠ 0#u64 := by
          intro zero
          change now.val < ip.host.want_wake.val at afterTick
          rw [zero] at afterTick
          simp at afterTick
        have nonmax : (ip.host.want_wake != core.num.U64.MAX) = true := by simp [max]
        have afterNow : now < ip.host.want_wake := afterTick
        by_cases later : ip.host.now < now
        · simp only [nonmax, later, ↓reduceIte, bind_ok, nonzero, not_le_of_gt afterNow]
        · simp only [nonmax, later, ↓reduceIte, bind_ok, nonzero, not_le_of_gt afterHost]
  have routes :
      (if (ip.host.routes4_len ||| ip.host.routes6_len) != 0#usize then
        Host.set_now (ipMem R MB) ip.host now else ok ip.host) = ok ip.host := by
    by_cases empty : (ip.host.routes4_len ||| ip.host.routes6_len) = 0#usize
    · simp [empty]
    · simpa [empty] using quiet.routeClock empty
  have owed :
      (if ip.host.icmp.len != 0#usize then Host.settle_owed (ipMem R MB) ip.host now
        else ok ip.host) = ok ip.host := by
    by_cases empty : ip.host.icmp.len = 0#usize
    · simp [empty]
    · simpa [empty] using quiet.owedSettled empty
  have reassembly :
      (if ip.reasm.earliest != core.num.U64.MAX then do
        let eff ← if now > ip.host.now then ok now else ok ip.host.now
        let wake ← reasm.Reassembly.wake (ipMem R MB) ip.reasm
        if wake ≤ eff then Ip.expire (ipMem R MB) ip eff else ok ip
      else ok ip) = ok ip := by
    rcases quiet.reassemblyFuture with max | ⟨afterTick, afterHost⟩
    · simp [max]
    · by_cases max : ip.reasm.earliest = core.num.U64.MAX
      · simp [max]
      · have nonmax : (ip.reasm.earliest != core.num.U64.MAX) = true := by simp [max]
        have afterNow : now < ip.reasm.earliest := afterTick
        unfold reasm.Reassembly.wake
        by_cases later : ip.host.now < now
        · simp only [nonmax, later, ↓reduceIte, bind_ok, not_le_of_gt afterNow]
        · simp only [nonmax, later, ↓reduceIte, bind_ok, not_le_of_gt afterHost]
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare (ipMem R MB) ip tick =
    ok (none, ip)
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
  rw [Machines.call_time_eq, Std.bind_ok, want, Std.bind_ok]
  simp only [lift, bind_ok]
  rw [routes, Std.bind_ok]
  rcases quiet.identFuture with zero | ⟨afterTick, afterHost⟩
  case' inl =>
    simp only [zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
    rw [← zero]
  case' inr =>
    have nonzero : (ip.host.ident4_wake != 0#u64) = true := by
      have ne : ip.host.ident4_wake ≠ 0#u64 := by
        intro zero
        change now.val < ip.host.ident4_wake.val at afterTick
        rw [zero] at afterTick
        simp at afterTick
      simp [ne]
    simp only [nonzero, ↓reduceIte, not_le_of_gt afterTick, not_le_of_gt afterHost,
      bind_ok, uncurry_apply_pair]
  all_goals
    change (do
      let h ← Host.path_mtu_clock (ipMem R MB) ip.host now
      _) = ok (none, ip)
    rw [quiet.pathClock, Std.bind_ok, owed, Std.bind_ok, reassembly, Std.bind_ok]
    cases quiet.head with
    | empty read => rw [read, Std.bind_ok]
    | deferred read retry nowEq => simp [read, retry, nowEq, bind_ok]
    | retry read pending same waiting =>
      rcases waiting with rfl | ⟨due, rfl, future⟩
      · simp [read, bind_ok, pending, same]
      · have notDue := not_le_of_gt future
        simp at notDue
        simp [read, bind_ok, pending, same, notDue]

/-- An exact quiet lower receipt for a transport cursor whose Link and IP
are settled, including the case with static routes or deferred ICMP. -/
theorem exactLowerQuiet_of_ip_prepare_quiet
    {D TM UM TE UE B G C O U P Rows Addr : Type}
    {point : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    (ready : LowerStackReady point.concrete.ifaceState.stack)
    (linkIdle : tx.Stack.needs_link_drain point.concrete.ifaceState.stack = ok false)
    (linkSettled :
      point.concrete.ifaceState.stack.link.now = Machines.callNow point.concrete.ifaceState.stack.last_now)
    (ipQuiet : IpPrepareQuietAt point.concrete.ifaceState.stack.ip point.concrete.ifaceState.stack.last_now) :
    ∃ pending,
      chainPrepare R MB
        (joinedView point.concrete.ifaceState point.concrete.sockets point.control).lower
        point.concrete.ifaceState.stack.last_now =
      ok (none, ⟨point.concrete.ifaceState.stack.link, point.concrete.ifaceState.stack.ip, pending⟩) :=
  exactLowerQuiet_of_settled_link ready.linkDue linkIdle linkSettled ready.ipClock ipQuiet.prepare_none

/-- The joined prepare reads both component fixed points and clears its
reservation, regardless of the previous reservation. -/
theorem chainPrepare_none_of_fixed_points (s : Stack R MB)
    (pending : layer.Pending (fictionet_interface_packets.Frame U32))
    (linkQuiet : linkTakes.LayerInst.prepare s.link s.last_now = ok (none, s.link))
    (ipQuiet : (ipLayer R MB).prepare s.ip s.last_now = ok (none, s.ip)) :
    chainPrepare R MB ⟨s.link, s.ip, pending⟩ s.last_now = ok (none, ⟨s.link, s.ip, .Nothing⟩) := by
  unfold chainPrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare layer.prepare_through
  rw [linkQuiet, Std.bind_ok, uncurry_apply_pair]
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
    (ipMem R MB) s.ip s.last_now = _ at ipQuiet
  simp [ipQuiet]

/-- The quiet receipt lives on the concrete stack and can be read at any
joined cursor for that stack. -/
theorem NetworkPrepareQuiet.of_fixed_points {s : Stack R MB}
    (linkQuiet : linkTakes.LayerInst.prepare s.link s.last_now = ok (none, s.link))
    (ipQuiet : (ipLayer R MB).prepare s.ip s.last_now = ok (none, s.ip)) :
    NetworkPrepareQuiet s :=
  ⟨.Nothing, chainPrepare_none_of_fixed_points s .Nothing linkQuiet ipQuiet⟩

/-- A lower call from a stack with an exact quiet prepare is idle and
retains the quiet prepare on its native writeback. -/
theorem LowerCall.keeps_network_prepare_quiet
    {D TM UM TE UE B G C O U P Rows Addr : Type}
    {driver : device.Device D} {now : time.Instant}
    {tcp : fictionet_layer_tcp.memory.Memory TM B G C O}
    {udp : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
    {before after : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    {answer : iface.Went} {frame : Option (Slice U8)}
    (call : LowerCall driver now tcp udp before answer frame after)
    (prior : before.joined.lower =
      (joinedView before.concrete.ifaceState before.concrete.sockets before.control).lower)
    (post : after.joined.lower =
      (joinedView after.concrete.ifaceState after.concrete.sockets after.control).lower)
    (quiet : NetworkPrepareQuiet before.concrete.ifaceState.stack) :
    answer = .Nothing ∧ frame = none ∧ NetworkPrepareQuiet after.concrete.ifaceState.stack := by
  let stack := before.concrete.ifaceState.stack
  obtain ⟨pending, prepared⟩ := (networkPrepareQuiet_iff stack before.control.networkPending).mp quiet
  have exactQuiet : chainPrepare R MB before.joined.lower stack.last_now =
      ok (none, ⟨stack.link, stack.ip, pending⟩) := by
    rw [prior]
    exact prepared
  by_cases idle : answer = .Nothing
  · subst answer
    cases call with
    | idle step preparedIdle _ _ _ =>
      have clock := (lower_step_keeps_last_now driver now step).1
      have returned := (Library.ok_pair_inj (preparedIdle.symm.trans exactQuiet)).2
      rw [post] at returned
      have link := congrArg (fun network : Network R MB => network.lower) returned
      have ip := congrArg (fun network : Network R MB => network.upper) returned
      refine ⟨rfl, rfl, ?_⟩
      unfold NetworkPrepareQuiet at quiet ⊢
      change after.concrete.ifaceState.stack.link = stack.link at link
      change after.concrete.ifaceState.stack.ip = stack.ip at ip
      rw [link, ip, clock]
      exact quiet
  · obtain ⟨header, next, offered⟩ := lower_attempted_network_prepare call idle
    rw [exactQuiet] at offered
    cases (Library.ok_pair_inj offered).1

/-- At an addressed transport cursor, the component fixed points give
the same quiet prepare on the exact joined network state. -/
theorem exactLowerQuiet_of_component_prepares
    {D TM UM TE UE B G C O U P Rows Addr : Type}
    {point : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    (_ready : LowerStackReady point.concrete.ifaceState.stack)
    (linkQuiet : linkTakes.LayerInst.prepare point.concrete.ifaceState.stack.link
      point.concrete.ifaceState.stack.last_now = ok (none, point.concrete.ifaceState.stack.link))
    (ipQuiet : IpPrepareQuietAt point.concrete.ifaceState.stack.ip point.concrete.ifaceState.stack.last_now) :
    ∃ pending,
      chainPrepare R MB
        (joinedView point.concrete.ifaceState point.concrete.sockets point.control).lower
        point.concrete.ifaceState.stack.last_now =
      ok (none, ⟨point.concrete.ifaceState.stack.link, point.concrete.ifaceState.stack.ip, pending⟩) :=
  (networkPrepareQuiet_iff point.concrete.ifaceState.stack point.control.networkPending).mp
    (NetworkPrepareQuiet.of_fixed_points linkQuiet ipQuiet.prepare_none)

#print axioms link_prepare_none_of_settled
#print axioms link_prepare_none_after_idle_of_future_deadlines
#print axioms link_prepare_none_after_empty_pull
#print axioms link_prepare_none_after_idle_of_deferral
#print axioms link_prune_owed_eq_self_of_fresh
#print axioms IpPrepareQuietAt.prepare_none
#print axioms IpPrepareQuietAt.of_settled_clock
#print axioms exactLowerQuiet_of_ip_prepare_quiet
#print axioms chainPrepare_none_of_fixed_points
#print axioms NetworkPrepareQuiet.of_fixed_points
#print axioms LowerCall.keeps_network_prepare_quiet
#print axioms exactLowerQuiet_of_component_prepares

end StackGlue.Poll
