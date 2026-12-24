import StackProofs.Top.Glue.PollNetTraceStartLower
import StackProofs.Top.Glue.PollBareIpLoopbackAddress
import StackProofs.Top.Glue.PollPublicPollJoinGroups
import StackProofs.Top.Glue.PollPublicPollJoinSetAnyIp
import StackProofs.Top.Glue.PollPublicPollJoinTimeout
import StackProofs.Top.Glue.PollNetTraceStationCallStep
import StackProofs.Top.Glue.PollNativeGivenSetters
import StackProofs.Top.Glue.PollPublicLearnNeighbourStage
import StackProofs.Top.Glue.PollNetTraceReceiveLimitConfigureStack
import StackProofs.Effect.GivenReads
import StackProofs.Effect.Sockets.Unblocked

/-! # What the interface setters and fresh construction leave of the stack's settings

Frame facts read from the existing Glue proofs, for `StandsAtStart` and the remaining interface
setters:
* fresh construction starts with `Addressing.NONE`, `GivenAddrs.NONE`, `GivenRoutes.NONE`,
  `any_ip = false`, and empty multicast group tables;
* every reached state has duplicate-free multicast group tables of length at most 8;
* `setAnyIp`, `joinGroup4/6`, `leaveGroup4/6`, `setReassemblyTimeout`, `setHardwareAddr`,
  `setIpAddrs`, and `learnNeighbour4` keep the receive limit, `any_ip`, multicast membership,
  given lists, and socket entries as each call's specification states. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p}

/-- `InterfaceOf.new` starts with no given addresses. -/
theorem iface_new_given_addrs {R MB : Usize} {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    (ran : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev')) :
    s.cx.given_addrs = fictionet_layer_ip.given.GivenAddrs.NONE := by
  unfold iface.InterfaceOf.new at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨stack, _, ran⟩ := Library.bind_ok_inv ran
  cases stack with
  | none => cases (Prod.mk.inj (Library.ok_inj ran)).1
  | some _ =>
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    cases Option.some.inj (Prod.mk.inj (Library.ok_inj ran)).1
    rfl

/-- Initial context, `any_ip`, and multicast group tables of a fresh network. -/
theorem publicNetStart_iface_fields {state : p.State} (start : PublicNetStart p state) :
    state.ifaceState.cx.addressing = iface.Addressing.NONE ∧
    state.ifaceState.cx.given_addrs = fictionet_layer_ip.given.GivenAddrs.NONE ∧
    state.ifaceState.cx.given_routes = fictionet_layer_ip.given.GivenRoutes.NONE ∧
    state.ifaceState.stack.ip.host.config.any_ip = false ∧
    (state.ifaceState.stack.ip.host.groups4_len.val ≤ 8 ∧ groups4Of state.ifaceState.stack.ip.host = []) ∧
    (state.ifaceState.stack.ip.host.groups6_len.val ≤ 8 ∧ groups6Of state.ifaceState.stack.ip.host = []) := by
  obtain ⟨_, unlimited, _, facts⟩ := new_iface_with_receive_policy start.ifaceNew start.limited
  have cxEq : state.ifaceState.cx = start.fresh.cx := congrArg iface.InterfaceOf.cx start.iface
  have ipEq : state.ifaceState.stack.ip = start.fresh.stack.ip :=
    congrArg (fun f : p.Iface => f.stack.ip) unlimited
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cfgEq, _⟩ := facts.readback
  have anyOff : start.fresh.stack.ip.host.config.any_ip = false := by rw [cfgEq]; rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, atStart⟩ := made_ip_of_iface_new start.ifaceNew
  have hStart : ipEvolvedStart _ [] [] [] publicInitialSix _ _ := by
    have runs := atStart.runs
    cases runs with
    | nil init => exact init
  have g4Empty : groups4Of start.fresh.stack.ip.host = [] := by
    unfold groups4Of
    rw [atStart.inv.toRoutedInv.groups4Take, hStart.1.2.2.1]
  have g6Empty : groups6Of start.fresh.stack.ip.host = [] := by
    unfold groups6Of
    rw [atStart.inv.toRoutedInv.groups6Take, hStart.1.2.2.2.1]
  refine ⟨by rw [cxEq]; exact facts.addressingNone,
    by rw [cxEq]; exact iface_new_given_addrs start.ifaceNew,
    by rw [cxEq]; exact iface_new_given_routes start.ifaceNew,
    by rw [ipEq]; exact anyOff,
    ⟨by rw [ipEq]; exact atStart.inv.toRoutedInv.groups4Len, by rw [ipEq]; exact g4Empty⟩,
    ⟨by rw [ipEq]; exact atStart.inv.toRoutedInv.groups6Len, by rw [ipEq]; exact g6Empty⟩⟩

/-- Every step of `IpNativeRoutedStep` preserves duplicate-free multicast group lists. -/
private theorem ipNativeRoutedStep_groups_nodup {c₀ : fictionet_layer_ip.Config} {st st' : IpEvolvedState}
    {e : IpNativeRoutedEv} (step : IpNativeRoutedStep c₀ st e st')
    (nodup4 : st.groups4.Nodup) (nodup6 : st.groups6.Nodup) :
    st'.groups4.Nodup ∧ st'.groups6.Nodup := by
  cases e with
  | orderedExpire4 _ _ _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := step
    exact ⟨nodup4, nodup6⟩
  | routedRedirect4 _ k _ _ _ _ _ =>
    cases k with
    | none =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      exact ⟨nodup4, nodup6⟩
    | some _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      exact ⟨nodup4, nodup6⟩
  | evolved ev =>
    obtain ⟨evStep, _, _⟩ := step
    cases ev with
    | normal _ =>
      obtain ⟨⟨_, _, _, rfl⟩, _⟩ := evStep
      exact ⟨nodup4, nodup6⟩
    | routed _ _ _ _ =>
      obtain ⟨_, _, _, _, _, _, _, rfl⟩ := evStep
      exact ⟨nodup4, nodup6⟩
    | taken _ _ _ _ _ =>
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := evStep
      exact ⟨nodup4, nodup6⟩
    | routedWrap4 _ _ _ _ _ _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := evStep
      rcases h with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ <;> exact ⟨nodup4, nodup6⟩
    | routedWrap6 _ _ _ _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := evStep
      exact ⟨nodup4, nodup6⟩
    | commit _ =>
      obtain ⟨_, rfl⟩ := evStep
      exact ⟨nodup4, nodup6⟩
    | configuredOut _ _ =>
      obtain ⟨_, _, _, _, _, rfl⟩ := evStep
      exact ⟨nodup4, nodup6⟩
    | configuredOutUnsent _ _ =>
      obtain ⟨_, _, _, _, rfl⟩ := evStep
      exact ⟨nodup4, nodup6⟩
    | configuredExpire4 _ _ _ =>
      obtain ⟨_, _, _, _, _, _, rfl⟩ := evStep
      exact ⟨nodup4, nodup6⟩
    | configuredReconfig6 _ _ _ _ _ =>
      obtain ⟨_, _, _, h⟩ := evStep
      rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨nodup4, nodup6⟩
    | setting sev =>
      cases sev with
      | anyIp _ _ =>
        obtain ⟨_, rfl⟩ := evStep
        exact ⟨nodup4, nodup6⟩
      | timeout _ _ =>
        obtain ⟨_, _, rfl⟩ := evStep
        exact ⟨nodup4, nodup6⟩
      | group change =>
        obtain ⟨tables, _, _, rfl⟩ := evStep
        cases change.call with
        | join4 _ => exact ⟨tables.1.nodup nodup4, tables.2 ▸ nodup6⟩
        | leave4 _ => exact ⟨tables.1.nodup nodup4, tables.2 ▸ nodup6⟩
        | join6 _ => exact ⟨tables.2 ▸ nodup4, tables.1.nodup nodup6⟩
        | leave6 _ => exact ⟨tables.2 ▸ nodup4, tables.1.nodup nodup6⟩

/-- Every reached state has bounded, duplicate-free multicast group tables. -/
theorem PublicLowerReached.groups_nodup {s : p.Iface} (lower : PublicLowerReached p s m) :
    s.stack.ip.host.groups4_len.val ≤ 8 ∧ s.stack.ip.host.groups6_len.val ≤ 8 ∧
    (groups4Of s.stack.ip.host).Nodup ∧ (groups6Of s.stack.ip.host).Nodup := by
  obtain ⟨_, _, _, _, _, st, atSt⟩ := lower.lower.ip
  have nodup : st.groups4.Nodup ∧ st.groups6.Nodup := by
    have runs := atSt.runs
    induction runs with
    | nil init =>
      rw [init.1.2.2.1, init.1.2.2.2.1]
      exact ⟨List.nodup_nil, List.nodup_nil⟩
    | snoc _ step ih => exact ipNativeRoutedStep_groups_nodup step ih.1 ih.2
  have inv := atSt.inv.toRoutedInv
  refine ⟨inv.groups4Len, inv.groups6Len, ?_, ?_⟩
  · unfold groups4Of; rw [inv.groups4Take]; exact nodup.1
  · unfold groups6Of; rw [inv.groups6Take]; exact nodup.2

/-- What a multicast group call changes and keeps on the stack: the receive limit and `any_ip` stay;
when refused both group tables stay; when accepted the called family updates by that group and the
other family stays. -/
theorem PublicReached.group_call_reads (reached : PublicReached p before m) {call : MulticastCall}
    {answer : Bool} {next : Stack p.R p.MB}
    (ran : call.run before.ifaceState.stack = ok (answer, next)) :
    next.link.receive_limit = before.ifaceState.stack.link.receive_limit ∧
    next.ip.host.config.any_ip = before.ifaceState.stack.ip.host.config.any_ip ∧
    (answer = false →
      (∀ g, Stack.has_group4 next g = Stack.has_group4 before.ifaceState.stack g) ∧
      (∀ g, Stack.has_group6 next g = Stack.has_group6 before.ifaceState.stack g)) ∧
    (answer = true → match call with
      | .join4 group =>
        (∀ g, Stack.has_group4 next g = ok true ↔
          Stack.has_group4 before.ifaceState.stack g = ok true ∨ g = group) ∧
        (∀ g, Stack.has_group6 next g = Stack.has_group6 before.ifaceState.stack g)
      | .leave4 group =>
        (∀ g, Stack.has_group4 next g = ok true ↔
          Stack.has_group4 before.ifaceState.stack g = ok true ∧ g ≠ group) ∧
        (∀ g, Stack.has_group6 next g = Stack.has_group6 before.ifaceState.stack g)
      | .join6 group =>
        (∀ g, Stack.has_group4 next g = Stack.has_group4 before.ifaceState.stack g) ∧
        (∀ g, Stack.has_group6 next g = ok true ↔
          Stack.has_group6 before.ifaceState.stack g = ok true ∨ g = group)
      | .leave6 group =>
        (∀ g, Stack.has_group4 next g = Stack.has_group4 before.ifaceState.stack g) ∧
        (∀ g, Stack.has_group6 next g = ok true ↔
          Stack.has_group6 before.ifaceState.stack g = ok true ∧ g ≠ group)) := by
  have kept := ipNativeUnified_group_kept (before := before.ifaceState.stack) reached.lower.lower.ip ran
  have hLimit : next.link.receive_limit = before.ifaceState.stack.link.receive_limit := by
    unfold MulticastKept at kept
    exact congrArg (fun s : Stack p.R p.MB => s.link.receive_limit) kept
  have hAny : next.ip.host.config.any_ip = before.ifaceState.stack.ip.host.config.any_ip := by
    unfold MulticastKept at kept
    exact congrArg (fun s : Stack p.R p.MB => s.ip.host.config.any_ip) kept
  obtain ⟨len4, len6, nodup4, nodup6⟩ := reached.lower.groups_nodup
  obtain ⟨_, _, _, _, _, _, atSt⟩ := reached.lower.lower.ip
  obtain ⟨_, receipt, ready⟩ := atSt.multicast_call (s := before.ifaceState.stack) ran
  refine ⟨hLimit, hAny, ?_, ?_⟩
  · rintro rfl
    cases receipt with
    | refused _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
  · rintro rfl
    have trans := receipt.transition nodup4 nodup6
    have groups : call.Groups before.ifaceState.stack.ip next.ip true := by cases receipt <;> assumption
    have eqU32 : ∀ a b : U32, a.bv = b.bv ↔ a = b := fun a b =>
      ⟨fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h), fun h => h ▸ rfl⟩
    have eqU128 : ∀ a b : U128, a.bv = b.bv ↔ a = b := fun a b =>
      ⟨fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h), fun h => h ▸ rfl⟩
    cases call with
    | join4 group =>
      refine ⟨fun g => ?_, fun g => StackEffect.has_group6_of_groups groups.2.1 groups.2.2 g⟩
      obtain ⟨b0, ran0, iff0⟩ := StackEffect.has_group4_iff before.ifaceState.stack g len4
      obtain ⟨b1, ran1, iff1⟩ := StackEffect.has_group4_iff next g ready.groups4
      rw [ran0, ran1, ok.injEq, ok.injEq, iff1, iff0, ← IpLayerMulticast.mem_bv, ← IpLayerMulticast.mem_bv]
      exact (trans.2 g.bv).trans (or_congr_right (eqU32 g group))
    | leave4 group =>
      refine ⟨fun g => ?_, fun g => StackEffect.has_group6_of_groups groups.2.1 groups.2.2 g⟩
      obtain ⟨b0, ran0, iff0⟩ := StackEffect.has_group4_iff before.ifaceState.stack g len4
      obtain ⟨b1, ran1, iff1⟩ := StackEffect.has_group4_iff next g ready.groups4
      rw [ran0, ran1, ok.injEq, ok.injEq, iff1, iff0, ← IpLayerMulticast.mem_bv, ← IpLayerMulticast.mem_bv]
      exact (trans.2 g.bv).trans (and_congr_right fun _ => not_congr (eqU32 g group))
    | join6 group =>
      refine ⟨fun g => StackEffect.has_group4_of_groups groups.2.1 groups.2.2 g, fun g => ?_⟩
      obtain ⟨b0, ran0, iff0⟩ := StackEffect.has_group6_iff before.ifaceState.stack g len6
      obtain ⟨b1, ran1, iff1⟩ := StackEffect.has_group6_iff next g ready.groups6
      rw [ran0, ran1, ok.injEq, ok.injEq, iff1, iff0, ← IpLayerMulticast.mem_bv, ← IpLayerMulticast.mem_bv]
      exact (trans.2 g.bv).trans (or_congr_right (eqU128 g group))
    | leave6 group =>
      refine ⟨fun g => StackEffect.has_group4_of_groups groups.2.1 groups.2.2 g, fun g => ?_⟩
      obtain ⟨b0, ran0, iff0⟩ := StackEffect.has_group6_iff before.ifaceState.stack g len6
      obtain ⟨b1, ran1, iff1⟩ := StackEffect.has_group6_iff next g ready.groups6
      rw [ran0, ran1, ok.injEq, ok.injEq, iff1, iff0, ← IpLayerMulticast.mem_bv, ← IpLayerMulticast.mem_bv]
      exact (trans.2 g.bv).trans (and_congr_right fun _ => not_congr (eqU128 g group))

/-- `Stack::copied` leaves the link layer untouched. -/
private theorem stack_copied_link {R MB : Usize} {s out : Stack R MB} (copied : Stack.copied s = ok out) :
    out.link = s.link := by
  unfold Stack.copied at copied
  iterate 8 obtain ⟨_, _, copied⟩ := Library.bind_ok_inv copied
  cases Library.ok_inj copied
  rfl

/-- `set_any_ip` sets `any_ip` and keeps the receive limit and both multicast group tables. -/
theorem PublicReached.set_any_ip_reads (reached : PublicReached p before m) {on : Bool} {next : Stack p.R p.MB}
    (ran : Stack.set_any_ip before.ifaceState.stack on = ok next) :
    next.link.receive_limit = before.ifaceState.stack.link.receive_limit ∧
    next.ip.host.config.any_ip = on ∧
    (∀ g, Stack.has_group4 next g = Stack.has_group4 before.ifaceState.stack g) ∧
    (∀ g, Stack.has_group6 next g = Stack.has_group6 before.ifaceState.stack g) := by
  obtain ⟨_, kept⟩ := ipNativeUnifiedRel_any_ip (before := before.ifaceState.stack) reached.lower.lower.ip ran
  obtain ⟨_, copy⟩ := set_any_ip_copies ran
  have hLink := stack_copied_link copy
  refine ⟨congrArg (·.receive_limit) hLink, by rw [kept.ip], ?_, ?_⟩
  · intro g
    exact StackEffect.has_group4_of_groups (by rw [kept.ip]) (by rw [kept.ip]) g
  · intro g
    exact StackEffect.has_group6_of_groups (by rw [kept.ip]) (by rw [kept.ip]) g

/-- `set_reassembly_timeout` keeps the receive limit, `any_ip`, and both multicast group tables. -/
theorem set_reassembly_timeout_reads {R MB : Usize} {s next : Stack R MB} {timeout : time.Duration} {answer : Bool}
    (ran : Stack.set_reassembly_timeout s timeout = ok (answer, next)) :
    next.link.receive_limit = s.link.receive_limit ∧
    next.ip.host.config.any_ip = s.ip.host.config.any_ip ∧
    (∀ g, Stack.has_group4 next g = Stack.has_group4 s g) ∧
    (∀ g, Stack.has_group6 next g = Stack.has_group6 s g) := by
  rcases StackEffect.set_reassembly_timeout_cases ran with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact ⟨rfl, rfl, fun g => StackEffect.has_group4_of_groups rfl rfl g,
      fun g => StackEffect.has_group6_of_groups rfl rfl g⟩
  · exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-- `set_hardware_addr` keeps the receive limit and IP's host (hence `any_ip` and multicast groups). -/
theorem PublicReached.set_hardware_addr_reads (reached : PublicReached p before m)
    {address : Option (Std.Array U8 6#usize)} {answer : Bool} {next : Stack p.R p.MB}
    (ran : Stack.set_hardware_addr before.ifaceState.stack address = ok (answer, next)) :
    next.link.receive_limit = before.ifaceState.stack.link.receive_limit ∧
    next.ip.host = before.ifaceState.stack.ip.host := by
  rcases stack_set_hardware_addr_moves reached ran with
    ⟨station, _, _, _, _, eq, _⟩ | ⟨_, _, eq, _⟩
  · have stackEq : next = { before.ifaceState.stack with
        link := withStationAddress before.ifaceState.stack.link station } :=
      congrArg (fun st : p.State => st.ifaceState.stack) eq
    rw [stackEq]
    exact ⟨rfl, rfl⟩
  · have stackEq : next = before.ifaceState.stack :=
      congrArg (fun st : p.State => st.ifaceState.stack) eq
    rw [stackEq]
    exact ⟨rfl, rfl⟩

/-- `set_ip_addrs` keeps the receive limit, `any_ip`, both multicast group tables, and the given
routes, and updates the given addresses iff accepted. -/
theorem PublicReached.set_ip_addrs_reads (reached : PublicReached p before m)
    {cidrs : Slice fictionet_layer_ip.given.GivenCidr} {answer : Bool} {next : p.Iface}
    (ran : iface.InterfaceOf.set_ip_addrs before.ifaceState cidrs = ok (answer, next)) :
    next.stack.link.receive_limit = before.ifaceState.stack.link.receive_limit ∧
    next.stack.ip.host.config.any_ip = before.ifaceState.stack.ip.host.config.any_ip ∧
    (∀ g, Stack.has_group4 next.stack g = Stack.has_group4 before.ifaceState.stack g) ∧
    (∀ g, Stack.has_group6 next.stack g = Stack.has_group6 before.ifaceState.stack g) ∧
    next.cx.given_routes = before.ifaceState.cx.given_routes ∧
    (answer = false → next.cx.given_addrs = before.ifaceState.cx.given_addrs) ∧
    (answer = true → fictionet_layer_ip.given.GivenAddrs.of cidrs = ok (some next.cx.given_addrs)) := by
  rcases set_ip_addrs_made ran with
    ⟨_, rfl, rfl⟩ | ⟨addrs, v4, n4, v6, n6, routing, mid, listed, _, _, _, configured, rfl⟩
  · exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, fun h => Bool.noConfusion h⟩
  · unfold iface.InterfaceOf.configure at configured
    obtain ⟨⟨installed, stack⟩, cfgRun, configured⟩ := Library.bind_ok_inv configured
    cases installed with
    | false =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj configured
      have same := stack_configure_native_refused cfgRun
      exact ⟨by rw [same], by rw [same], fun _ => by rw [same], fun _ => by rw [same],
        rfl, fun _ => rfl, fun h => Bool.noConfusion h⟩
    | true =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj configured
      have hLimit : stack.link.receive_limit = before.ifaceState.stack.link.receive_limit :=
        (stack_configure_unbounded cfgRun).2
      obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := reached.lower.lower.ip
      have atNext := (atSt.commit_step (stack_configure_unbounded cfgRun).1).1
      have hAny0 : before.ifaceState.stack.ip.host.config.any_ip = st.anyIp := by
        have eq := congrArg fictionet_layer_ip.Config.any_ip (atSt.inv.toRoutedInv.cfgEq.trans atSt.cfgBase)
        exact eq
      have hAny1 : stack.ip.host.config.any_ip = st.anyIp := by
        have eq := congrArg fictionet_layer_ip.Config.any_ip (atNext.inv.toRoutedInv.cfgEq.trans atNext.cfgBase)
        exact eq
      have hG4 : ∀ g, Stack.has_group4 stack g = Stack.has_group4 before.ifaceState.stack g := by
        intro g
        obtain ⟨b0, ran0, iff0⟩ := StackEffect.has_group4_iff before.ifaceState.stack g atSt.inv.toRoutedInv.groups4Len
        obtain ⟨b1, ran1, iff1⟩ := StackEffect.has_group4_iff stack g atNext.inv.toRoutedInv.groups4Len
        have same : b1 = b0 := by
          rw [Bool.eq_iff_iff, iff1, iff0]
          unfold groups4Of
          rw [atNext.inv.toRoutedInv.groups4Take, atSt.inv.toRoutedInv.groups4Take]
        rw [ran1, ran0, same]
      have hG6 : ∀ g, Stack.has_group6 stack g = Stack.has_group6 before.ifaceState.stack g := by
        intro g
        obtain ⟨b0, ran0, iff0⟩ := StackEffect.has_group6_iff before.ifaceState.stack g atSt.inv.toRoutedInv.groups6Len
        obtain ⟨b1, ran1, iff1⟩ := StackEffect.has_group6_iff stack g atNext.inv.toRoutedInv.groups6Len
        have same : b1 = b0 := by
          rw [Bool.eq_iff_iff, iff1, iff0]
          unfold groups6Of
          rw [atNext.inv.toRoutedInv.groups6Take, atSt.inv.toRoutedInv.groups6Take]
        rw [ran1, ran0, same]
      exact ⟨hLimit, hAny1.trans hAny0.symm, hG4, hG6, rfl, fun h => Bool.noConfusion h, fun _ => listed⟩

/-- `learn_neighbour4` keeps the receive limit, IP's host, and all socket entry arrays, TCP epoch,
and TCP clock. -/
theorem learn_neighbour4_reads {address : U32} {link : Std.Array U8 6#usize}
    {next : Stack p.R p.MB} {told : p.Sockets}
    (ran : Stack.learn_neighbour4 (sockets.SocketSet.Insts.Fictionet_stackUpper p.tcp p.udp)
      before.ifaceState.stack before.sockets address link = ok (next, told)) :
    next.link.receive_limit = before.ifaceState.stack.link.receive_limit ∧
    next.ip.host = before.ifaceState.stack.ip.host ∧
    told.tcp.entries = before.sockets.tcp.entries ∧
    told.tcp.epoch = before.sockets.tcp.epoch ∧
    told.tcp.now = before.sockets.tcp.now ∧
    told.udp.entries = before.sockets.udp.entries := by
  have frame := stack_learn_neighbour4_frame ran
  obtain ⟨_, heard⟩ := stack_learn_neighbour4_told ran
  obtain ⟨_, _, _, udpUnb, sockEq⟩ := StackEffect.socket_unblocked_ran heard
  have udpEntries := StackEffect.udp_unblock_entries udpUnb
  refine ⟨by rw [frame], by rw [frame], by rw [sockEq], by rw [sockEq], by rw [sockEq], by rw [sockEq]; exact udpEntries⟩

#print axioms iface_new_given_addrs
#print axioms publicNetStart_iface_fields
#print axioms PublicLowerReached.groups_nodup
#print axioms PublicReached.group_call_reads
#print axioms PublicReached.set_any_ip_reads
#print axioms set_reassembly_timeout_reads
#print axioms PublicReached.set_hardware_addr_reads
#print axioms PublicReached.set_ip_addrs_reads
#print axioms learn_neighbour4_reads

end StackGlue.Poll
