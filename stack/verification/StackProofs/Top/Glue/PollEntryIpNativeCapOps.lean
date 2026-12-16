import StackProofs.Top.Glue.PollEntryIpNativeCapSixFrame
import StackProofs.Top.Glue.PollEntryIpNativeHeader
import StackProofs.Top.Glue.PollEntryIpNativeCommitReplay
import StackProofs.Top.Glue.PollEntryIpConfiguredV6Origin

/-! # Capacity-aware native IP operations across `68..65535`

Lifts constructor seeding, boundary callbacks, `set_acquiring4`, empty-route
`Stack.configure`, `call` (`maxSizes` and `pathTooBig`), `unblocked`, `wake`,
`want`, and empty-route `header` / `wrap` / `headerRefusal` onto
`IpNativeCapEvolvedRel` and `IpNativeEmptyRoutesCapRel` over the unchanged
`ipNativeEvolvedRfc`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open IpLayerSix (assignedFrom)
open IpLayerReconfig (assigned_configuredOf)
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

section CapCoreOps

variable {R MB : Usize}

private theorem cap_forall₂_snoc {α β : Type} {P : α → β → Prop}
    {xs : List α} {ys : List β} {x : α} {y : β}
    (h : List.Forall₂ P xs ys) (hxy : P x y) : List.Forall₂ P (xs ++ [x]) (ys ++ [y]) := by
  induction h with
  | nil => exact .cons hxy .nil
  | cons hab _ ih => exact .cons hab ih

theorem IpNativeCapEvolvedAt.mtu_eq_base
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (atSt : IpNativeCapEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    s.host.config.mtu = c₀.mtu := by
  have h1 : (withShadowSix s e6).host.config = c := atSt.inv.shadowInv.cfgEq
  change s.host.config = c at h1
  rw [h1, atSt.cfgBase]

theorem IpNativeCapEvolvedAt.snoc_normal
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {ev : Whole.Ev} {q' : Whole.State}
    (atSt : IpNativeCapEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hStep : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q ev q')
    (hNr : ¬ ev.Reconfig) :
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
      (l ++ [.normal ev]) { st with q := q' } :=
  .snoc atSt.runs ⟨q', (Whole.hostStep_iff hNr).2 (by
    change Whole.Step (st.hostConfig c₀) ipChoices st.q ev q'
    rw [atSt.hostConfig_eq]; exact hStep), rfl⟩

theorem IpNativeCapEvolvedRel.kept {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (rel : IpNativeCapEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel; exact atSt.kept

theorem IpNativeCapEvolvedRel.egressMtu {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (rel : IpNativeCapEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    IpEgressMtu c₀.mtu s := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel; exact atSt.inv.egressMtu atSt.mtu_eq_base

private def capTakesV6 (c : Config) (ev : IpEvolvedEv) : Prop :=
  ∃ p g, ipEvolvedBelow c ev = [.input (.ipv6 p g)]

private theorem cap_step_reasm_entry {c s s' ev} (step : IpNativeEvolvedStep c s ev s') :
    ∀ kr ∈ s'.q.reasm, kr ∈ s.q.reasm ∨ (∃ a b pr i, kr.1 = .v4 a b pr i) ∨ capTakesV6 c ev := by
  cases ev with
  | normal e => obtain ⟨q, took, rfl⟩ := step; have entries := hostStep_reasm_entry took; exact entries
  | routed e now sg4 sg6 =>
    obtain ⟨nonConfig, _, _, _, q, took, rfl⟩ := step
    have native : Whole.HostStep (.fixed (hostConfigWithStatic (s.hostConfig c) sg4 sg6))
        RfcFormIpReading.ipHostChoices s.q e q := (Whole.hostStep_iff nonConfig).2 took
    have entries := hostStep_reasm_entry native; exact entries
  | routedWrap4 _ _ _ _ _ =>
    obtain ⟨_, _, _, _, hre, _, _⟩ := ipEvolvedStep_routedWrap4_frame_fields step
    exact fun _ h => Or.inl (hre ▸ h)
  | routedWrap6 _ _ _ =>
    obtain ⟨_, _, _, _, hre, _, _⟩ := ipEvolvedStep_routedWrap6_frame_fields step
    exact fun _ h => Or.inl (hre ▸ h)
  | commit _ => obtain ⟨_, rfl⟩ := step; exact fun _ h => Or.inl h
  | configuredOut _ _ => obtain ⟨_, _, _, _, _, rfl⟩ := step; exact fun _ h => Or.inl h
  | configuredOutUnsent _ _ => obtain ⟨_, _, _, _, rfl⟩ := step; exact fun _ h => Or.inl h
  | configuredExpire4 _ _ _ => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact fun _ h => Or.inl (List.mem_filter.mp h).1
  | configuredReconfig6 _ _ _ _ _ =>
    obtain ⟨_, _, moved⟩ := step; rcases moved with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact fun _ h => Or.inl h

private theorem cap_runs_v6_reasm_origin {c e4 g4 g6 six log s}
    (run : IpNativeEvolvedRuns c e4 g4 g6 six log s) :
    ∀ kr ∈ s.q.reasm, (∃ a b i, kr.1 = .v6 a b i) → ∃ e ∈ log, capTakesV6 c e := by
  induction run with
  | nil initial => intro kr held; rw [initial.2.2.2.2.1.fields.reasm_nil] at held; cases held
  | @snoc before s s' e _ step ih =>
    intro kr held key
    rcases cap_step_reasm_entry step kr held with prior | ⟨a, b, pr, i, v4⟩ | took
    · obtain ⟨origin, member, evidence⟩ := ih kr prior key
      exact ⟨origin, List.mem_append_left _ member, evidence⟩
    · obtain ⟨_, _, _, v6⟩ := key; rw [v4] at v6; cases v6
    · exact ⟨e, List.mem_append_right _ (List.mem_singleton_self e), took⟩

private theorem cap_step_v6_transport_origin {c s s' ev} (step : IpNativeEvolvedStep c s ev s')
    {pr : Nat} {d : Received} (source : d.source.length = 16)
    (made : Whole.Up.upward (.transport pr d) ∈ ipEvolvedUp c ev) :
    capTakesV6 c ev ∨ ∃ kr ∈ s.q.reasm, ∃ a b i, kr.1 = .v6 a b i := by
  cases ev with
  | normal e => obtain ⟨q, took, rfl⟩ := step; have origin := hostStep_v6_transport_origin took (pr' := pr) source; exact origin made
  | routed e now sg4 sg6 =>
    obtain ⟨nonConfig, _, _, _, q, took, rfl⟩ := step
    have native : Whole.HostStep (.fixed (hostConfigWithStatic (s.hostConfig c) sg4 sg6))
        RfcFormIpReading.ipHostChoices s.q e q := (Whole.hostStep_iff nonConfig).2 took
    have origin := hostStep_v6_transport_origin native (pr' := pr) source; exact origin made
  | routedWrap4 _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := step; cases made
  | routedWrap6 _ _ _ =>
    obtain ⟨_, _, _, _, rfl, _⟩ := step; cases made
  | _ => cases made

private theorem cap_runs_v6_transport_origin {c e4 g4 g6 six log s}
    (run : IpNativeEvolvedRuns c e4 g4 g6 six log s) {pr : Nat} {d : Received} (source : d.source.length = 16)
    (made : Whole.Up.upward (.transport pr d) ∈ log.flatMap (ipEvolvedUp c)) :
    ∃ e ∈ log, capTakesV6 c e := by
  induction run with
  | nil _ => cases made
  | @snoc before s s' e prior step ih =>
    rw [List.flatMap_append, List.flatMap_singleton] at made
    rcases List.mem_append.mp made with earlier | current
    · obtain ⟨origin, member, took⟩ := ih earlier; exact ⟨origin, List.mem_append_left _ member, took⟩
    · rcases cap_step_v6_transport_origin step source current with took | ⟨kr, held, key⟩
      · exact ⟨e, List.mem_append_right _ (List.mem_singleton_self e), took⟩
      · obtain ⟨origin, member, took⟩ := cap_runs_v6_reasm_origin prior kr held key
        exact ⟨origin, List.mem_append_left _ member, took⟩

theorem IpNativeCapEvolvedRel.v6_transport_from_below {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (rel : IpNativeCapEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h)
    {pr : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    (handed : (Ev.up (.record (.Upward (.Transport pr dg))) : IpEv) ∈ h)
    {a b : U128} (v6 : dg.endpoints = .V6 a b) :
    ∃ bytes mc, (Ev.below (ToIp.Packet (.Ipv6 bytes mc)) : IpEv) ∈ h := by
  have kept := rel.kept
  obtain ⟨pr', d, made, source⟩ := read_v6_transport kept.up handed v6
  obtain ⟨_, run⟩ := kept.allowed
  obtain ⟨e, member, p, g, took⟩ := cap_runs_v6_transport_origin run source made
  have input : Whole.Below.input (.ipv6 p g) ∈ l.flatMap (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).below :=
    List.mem_flatMap.mpr ⟨e, member, by change Whole.Below.input (.ipv6 p g) ∈ ipEvolvedBelow c₀ e; rw [took]; exact List.mem_singleton_self _⟩
  rw [kept.below] at input; exact mem_tookBelow_ipv6 [] h input

theorem IpNativeCapEvolvedRel.stack_copied_udpSourcesValid {c₀ e4₀ g4 g6 six₀ ctor} {before out : Stack R MB} {l h}
    (rel : IpNativeCapEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor before.ip l h)
    (returned : Stack.copied before = ok out) : StackUdpSourcesValid out := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel
  have inv := atSt.inv.shadowInv
  obtain ⟨s4, reads4, _, take4⟩ := inv.addr4
  obtain ⟨s6, reads6, _, take6⟩ := inv.addr6
  have read4 : s4 = before.ip.host.v4.to_slice := (Library.ok_inj reads4).symm
  have read6 : s6 = before.ip.host.v6.to_slice := (Library.ok_inj reads6).symm
  subst s4; subst s6; rw [Array.val_to_slice] at take4 take6
  have take4' : before.ip.host.v4.val.take before.ip.host.v4_len.val = _ := take4
  have take6' : before.ip.host.v6.val.take before.ip.host.v6_len.val = _ := take6
  have hCfgEq : before.ip.host.config = _ := inv.cfgEq
  exact stack_copied_udpSourcesValid_of_readback (by rw [hCfgEq]; exact inv.anyIpOff)
    (by simpa only [liveAddrs4, take4'] using inv.cfgOk.addrs4_ok)
    (by simpa only [liveAddrs6, take6'] using fun e he => (inv.cfgOk.addrs6_ok e he).2.1) returned

theorem IpNativeEmptyRoutesCapRel.kept {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (rel : IpNativeEmptyRoutesCapRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h := rel.1.kept

theorem IpNativeEmptyRoutesCapRel.egressMtu {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (rel : IpNativeEmptyRoutesCapRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    IpEgressMtu c₀.mtu s := rel.1.egressMtu

theorem IpNativeEmptyRoutesCapRel.v6_transport_from_below
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (rel : IpNativeEmptyRoutesCapRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h)
    {pr : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    (handed : (Ev.up (.record (.Upward (.Transport pr dg))) : IpEv) ∈ h)
    {a b : U128} (v6 : dg.endpoints = .V6 a b) :
    ∃ bytes mc, (Ev.below (ToIp.Packet (.Ipv6 bytes mc)) : IpEv) ∈ h :=
  rel.1.v6_transport_from_below handed v6

theorem IpNativeEmptyRoutesCapRel.stack_copied_udpSourcesValid
    {c₀ e4₀ g4 g6 six₀ ctor} {before out : Stack R MB} {l h}
    (rel : IpNativeEmptyRoutesCapRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor before.ip l h)
    (returned : Stack.copied before = ok out) :
    StackUdpSourcesValid out :=
  rel.1.stack_copied_udpSourcesValid returned

/-- Constructor seed for `IpNativeEmptyRoutesCapRel` directly from `InterfaceOf.new`
across the full `68..65535` MTU range. -/
theorem ipNativeEmptyRoutesCapRel_start_of_iface_new {D : Type}
    (driver : device.Device D)
    (address : Option (Std.Array U8 6#usize))
    (linkSources : fictionet_layer_link.Sources)
    (ports : fictionet_core.entropy.PortSource)
    (dev dev' : D) (now : time.Instant) (s : iface.InterfaceOf R MB)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev')) :
    ∃ (mtu : Usize) (loopback : Bool),
      s.cx.device_ip_mtu.val = mtu.val ∧
      68 ≤ mtu.val ∧ mtu.val ≤ 65535 ∧
      max 576 mtu.val ≤ s.stack.ip.reasm.data_max.val + 20 ∧
      IpPayloadFitsMtu s.stack.ip ∧
      IpEgressMtu mtu s.stack.ip ∧
      IpNativeEmptyRoutesCapRel (R := R) (MB := MB) (initStackIpConfig mtu loopback) [] [] []
        (RfcFormIpReading.ipSixOf 0#u128 [])
        (fun q => q = IpLayerBuild.initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.count.val
          s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
          (some s.stack.ip.reasm.data_max.val) (RfcFormIpReading.ipSixOf 0#u128 []))
        s.stack.ip [] [] ∧
      EmptyContextRoutes s.cx := by
  obtain ⟨mtu, loopback, hMtu, h68, hMax, hRoom, hPay, hEgress, ipStart, hCtx⟩ :=
    ipNativeEmptyRoutesRel_start_of_iface_new driver address linkSources ports dev dev' now s ifaceNew
  obtain ⟨⟨c, e4, e6, r4, r6, st, atSt⟩, hEmpty⟩ := ipStart
  have hInitSix : st.q.six = RfcFormIpReading.ipSixOf 0#u128 [] := by
    have hr := atSt.runs
    generalize hl : ([] : List IpEvolvedEv) = l0 at hr
    cases hr with
    | nil h0 => exact h0.2.2.2.2.2.1
    | snoc _ _ => exact absurd hl (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)).symm
  have hAssNil : st.q.six.assigned = [] := by
    rw [hInitSix]; rfl
  have hAssFromNil : assignedFrom s.stack.ip.host.six 0 = [] := by
    have hMap := assigned_configuredOf s.stack.ip.host.six st.q.six atSt.inv.six.configured
    rw [hAssNil] at hMap
    exact List.map_eq_nil_iff.mp hMap.symm
  exact ⟨mtu, loopback, hMtu, h68, hMax, hRoom, hPay, hEgress,
    ⟨⟨c, e4, e6, r4, r6, st, atSt.toCap (by rw [hAssNil]; exact Nat.zero_le _)⟩,
      hEmpty, fun _ => hAssFromNil⟩, hCtx⟩

/-- Native IP boundary witness for `IpNativeEmptyRoutesCapRel`. -/
theorem ipNativeEmptyRoutesCapBoundaryWitness
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop} :
    IpBoundaryWitness R MB (IpNativeEmptyRoutesCapRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) := by
  apply IpBoundaryWitness.of_ringWf_and_fields
  · rintro _ _ _ ⟨⟨_, _, _, _, _, _, atIp⟩, _, _⟩
    exact ipIcmpRingWf_of_owes atIp.inv.shadowInv.owed
  · rintro _ _ _ deferAt retry ⟨⟨c, e4, e6, r4, r6, st, atIp⟩, hEmpty, hLow⟩
    exact ⟨⟨c, e4, e6, r4, r6, st, { atIp with inv := atIp.inv.with_retry deferAt retry }⟩, hEmpty, hLow⟩
  · rintro s l h ⟨⟨c, e4, e6, r4, r6, st, atIp⟩, hEmpty, hLow⟩
    refine ⟨⟨c, e4, e6, r4, r6, st,
      { atIp with inv := atIp.inv.with_failed_v6 0#u64, kept := ?_ }⟩, hEmpty, hLow⟩
    by_cases empty : s.failed_v6 = 0#u64
    · simpa [empty] using atIp.kept
    · simpa [empty] using kept_append_failedUp atIp.kept s.failed_v6.val
  · rintro _ _ _ token ⟨⟨c, e4, e6, r4, r6, st, atIp⟩, hEmpty, hLow⟩
    exact ⟨⟨c, e4, e6, r4, r6, st,
      { atIp with kept := kept_append_failed atIp.kept token.val rfl }⟩, hEmpty, hLow⟩
  · rintro _ _ _ _ token ⟨⟨c, e4, e6, r4, r6, st, atIp⟩, hEmpty, hLow⟩
    exact ⟨⟨c, e4, e6, r4, r6, st,
      { atIp with kept := kept_insert_waiting_before_deferred atIp.kept token.val rfl }⟩, hEmpty, hLow⟩

/-- `Ip.set_acquiring4` preserves `IpNativeCapEvolvedRel`. -/
theorem IpNativeCapEvolvedRel.set_acquiring4_step
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeCapEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) (enabled : Bool) :
    ∃ s', Ip.set_acquiring4 (ipMem R MB) s enabled = ok s' ∧
      s'.host.six = s.host.six ∧
      IpNativeCapEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s'
        (l ++ [.normal (.setAcquiring4 enabled)]) (h ++ [.above (.call (.acquiring enabled))]) := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  let s' : StackDriven.IpState R MB :=
    { s with host := { s.host with acquiring4 := if enabled then .OnLink else .No } }
  have hSet : Ip.set_acquiring4 (ipMem R MB) s enabled = ok s' := by
    unfold Ip.set_acquiring4; cases enabled <;> rfl
  let q' : Whole.State := { st.q with acquiring4 := enabled }
  have hRuns' := atSt.snoc_normal (q' := q') (ev := .setAcquiring4 enabled) rfl (by simp [Whole.Ev.Reconfig])
  have hRunsInit' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.normal (.setAcquiring4 enabled)])
      { st with q := q' } :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
      hRuns'
  have hInvSh' : IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 (withShadowSix s' e6)
      { withShadowQSix st.q s.host.six e6 with acquiring4 := enabled } :=
    { atSt.inv.shadowInv with
      pmax := atSt.inv.shadowInv.pmax.frame rfl rfl rfl
      routeCache := ⟨atSt.inv.shadowInv.routeCache.last4_empty, atSt.inv.shadowInv.routeCache.last6_valid⟩
      acquiring4 := by cases enabled <;> rfl }
  have hInv' : IpNativeCapInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q' :=
    atSt.inv.of_shadowStep (s' := s') (qSh' := { withShadowQSix st.q s.host.six e6 with acquiring4 := enabled })
      rfl rfl rfl hInvSh'
  have hB : ipEvolvedBelow c₀ (.normal (.setAcquiring4 enabled)) = [] := rfl
  have hA : ipEvolvedAbove c₀ (.normal (.setAcquiring4 enabled)) = [.setAcquiring4 enabled] := rfl
  have hU : ipEvolvedUp c₀ (.normal (.setAcquiring4 enabled)) = [] := rfl
  have hD : ipEvolvedDown c₀ (.normal (.setAcquiring4 enabled)) = [] := rfl
  have hKept' : Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      (l ++ [.normal (.setAcquiring4 enabled)]) (h ++ [.above (.call (.acquiring enabled))]) := by
    refine ⟨⟨_, hRunsInit'⟩, ?_, ?_, ?_, ?_⟩
    · simpa [tookBelow_append, tookBelow, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hB,
        List.flatMap_append] using atSt.kept.below
    · simpa [tookAbove_append, tookAbove, RfcFormIpReading.ipReading, ipNativeEvolvedRfc,
        Machines.Rfc.ofSteps, hA, List.flatMap_append] using
        congrArg (· ++ [Whole.FromTransport.setAcquiring4 enabled]) atSt.kept.above
    · simpa [Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil,
        ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hU, List.flatMap_append] using atSt.kept.up
    · simpa [Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons,
        List.filterMap_nil, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hD, List.flatMap_append] using
        atSt.kept.down
  exact ⟨s', hSet, rfl, c, e4, e6, r4, r6, { st with q := q' }, {
    cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq, routes4Eq := atSt.routes4Eq
    routes6Eq := atSt.routes6Eq, runs := hRuns', inv := hInv', v6_entries := atSt.v6_entries
    kept := hKept'
    now_eq := by
      show s.host.now.val = _
      rw [atSt.now_eq, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero]
    aged := atSt.aged }⟩

theorem ipNativeEmptyRoutesCapRel_acquireStep
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop) :
    IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        Ip.set_acquiring4 (ipMem R MB) ip (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) active => acquiringEnabled link.medium active)
      (fun active => IpEvolvedEv.normal (.setAcquiring4 active))
      RfcFormIpReading.IpCall.acquiring
      (IpNativeEmptyRoutesCapRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) := by
  intro link ip g h active rel
  obtain ⟨s', hSet, hSix, hRel'⟩ := rel.1.set_acquiring4_step (acquiringEnabled link.medium active)
  exact ⟨s', hSet, hRel', rel.2.1.of_sameRouteLens (ip_set_acquiring4_keeps_route_lens hSet),
    fun hLt => by rw [hSix]; exact rel.2.2 hLt⟩

/-- Completed `Stack.configure = ok (true, out)` preserves `IpNativeCapEvolvedRel`
with zero `SixFitAddressing` restriction (every configured IPv6 address begins
unassigned, so `assignedFrom out.ip.host.six 0 = []`). -/
theorem ipNativeCapEvolvedRel_configure_commit
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : Routing}
    {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeCapEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor before.ip l h)
    (returned : Stack.configure before addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out)) :
    ∃ es₂,
      IpNativeCapEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor out.ip (l ++ es₂) h ∧
      assignedFrom out.ip.host.six 0 = [] := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  obtain ⟨post, owed⟩ := stack_configure_native_readback atSt.inv.nativeBounds atSt.inv.shadowInv.owed returned
  let c' : Config :=
    { c with gateway4 := routing.gateway4, gateway6 := IpLayerSix.gatewayOf out.ip.host.six }
  let six' : Whole.Six :=
    ⟨configuredOf out.ip.host.six, [], routerOf out.ip.host.six.gateway,
      routerOf out.ip.host.six.router⟩
  let ev : IpEvolvedEv := .commit routing.gateway4 (liveGateway6 out.ip)
    (liveAddrs4 out.ip) (liveRoutes4 out.ip) (liveRoutes6 out.ip) six'
  have hDefR : six'.defaultRouter = routerOf (liveGateway6 out.ip) := by
    rw [post.gateway6Eq]
    unfold Whole.Six.defaultRouter IpLayerSix.gatewayOf
    by_cases hg : out.ip.host.six.gateway = 0#u128 <;> simp [six', hg, routerOf]
  let st' : IpEvolvedState :=
    { gateway4 := routing.gateway4, addrs4 := liveAddrs4 out.ip
      routes4 := liveRoutes4 out.ip, routes6 := liveRoutes6 out.ip
      q := { st.q with
        paths := { st.q.paths with routes := [] }
        owed := st.q.owed.filterMap (IpLayerDropTo.revalidate_frame6 (liveGateway6 out.ip) [])
        pmtu4 := ⟨st.q.pmtu4.count, fun _ => none, fun _ => none, fun _ => false⟩
        six := six' } }
  have hRuns' : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
      (l ++ [ev]) st' := .snoc atSt.runs ⟨rfl, hDefR, rfl⟩
  have hRunsInit' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) st' :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
      hRuns'
  have hCfgBase' : c' = { st'.settings c₀ with gateway4 := st'.gateway4, gateway6 := c'.gateway6 } := by
    show { c with gateway4 := routing.gateway4, gateway6 := IpLayerSix.gatewayOf out.ip.host.six } = _
    rw [atSt.cfgBase]
  have postSh : IpNativePostCommit { before with ip := withShadowSix before.ip e6 }
      addrs6 addrs6Len routing out :=
    ⟨⟨post.aux.stable, post.aux.mtuEq, post.aux.hopLimitEq, post.aux.reasmTimeoutEq,
      post.aux.pmtuExpiryEq, post.aux.loopbackEq, post.aux.anyIpEq, post.aux.groups4Eq,
      post.aux.groups4LenEq, post.aux.groups6Eq, post.aux.groups6LenEq, post.aux.limitEq,
      post.aux.limit4Eq, post.aux.ident4Eq, post.aux.ident4WakeEq, post.aux.pmtu6Eq,
      post.aux.pathMtuEntriesEq, post.aux.hasPmtu6Eq, post.aux.linkMtu6Eq,
      post.aux.addressLimitsEq, post.aux.routeLimitsEq, post.aux.icmpCountEq,
      post.aux.icmpSizeEq, post.aux.icmpStartEq, post.aux.sixRouterEq⟩,
      post.bounds, post.configEq, post.v4Ok, post.v6Empty, post.liveAddrs6Empty,
      post.gateway4Eq, post.gateway6Eq, post.sixLenEq, post.sixGatewayEq, post.sixChangesEq,
      post.sixAddrsEq, post.sixAssignedFalse, post.sixDeprecatedFalse, post.sixValid,
      post.routes4LenEq, post.routes6LenEq, post.routes4Eq, post.routes6Eq,
      post.redirect4Cleared, post.last4Cleared, post.last6Cleared, post.pmtu4Cleared,
      post.payloadMax4, post.payloadMax6⟩
  have hInvNat := ipNativeEvolvedInv_post_commit_rebuild atSt.inv.shadowInv postSh owed
  have hAssEmpty : st'.q.six.assigned = [] := by
    have hEq := hInvNat.six.held_assigned
    exact hEq.symm
  have hAssFromEmpty : assignedFrom out.ip.host.six 0 = [] := by
    have hMap := assigned_configuredOf out.ip.host.six st'.q.six hInvNat.six.configured
    rw [hAssEmpty] at hMap
    exact List.map_eq_nil_iff.mp hMap.symm
  have hInvCap : IpNativeCapInv c' (liveAddrs4 out.ip) [] (liveRoutes4 out.ip) (liveRoutes6 out.ip)
      st.groups4 st.groups6 out.ip st'.q :=
    hInvNat.toCap (by rw [hAssEmpty]; exact Nat.zero_le _)
  refine ⟨[ev], ⟨c', liveAddrs4 out.ip, [], liveRoutes4 out.ip, liveRoutes6 out.ip, st', {
    cfgBase := hCfgBase', addrs4Eq := rfl, routes4Eq := rfl, routes6Eq := rfl
    runs := hRuns', inv := hInvCap, v6_entries := atSt.v6_entries
    kept := ⟨⟨st', hRunsInit'⟩,
      by simpa [ipNativeEvolvedRfc, Machines.Rfc.ofSteps, ipEvolvedBelow, ev, List.flatMap_append] using atSt.kept.below,
      by simpa [ipNativeEvolvedRfc, Machines.Rfc.ofSteps, ipEvolvedAbove, ev, List.flatMap_append] using atSt.kept.above,
      by simpa [Machines.Rfc.madeUp, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, ipEvolvedUp, ev, List.flatMap_append] using atSt.kept.up,
      by simpa [Machines.Rfc.madeDown, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, ipEvolvedDown, ev, List.flatMap_append] using atSt.kept.down⟩
    now_eq := by
      rw [post.aux.stable.2.2.2.2.1, atSt.now_eq, IpLayerTop.latest_append,
        latest_singleton_none _ _ rfl, Nat.max_zero]
    aged := by show st.q.aged = out.ip.host.now.val; rw [post.aux.stable.2.2.2.2.1]; exact atSt.aged }⟩,
    hAssFromEmpty⟩

/-- Completed empty-route `Stack.configure = ok (true, out)` preserves
`IpNativeEmptyRoutesCapRel` (zero `SixFitAddressing` restriction). -/
theorem ipNativeEmptyRoutesCapRel_configure_empty
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop} :
    IpConfigureEmptyCommitStep (R := R) (MB := MB)
      (IpNativeEmptyRoutesCapRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) := by
  intro before out addrs4 addrs4Len addrs6 addrs6Len routing g₂ h₂ rel hEmpty hCfg
  obtain ⟨es₂, hCap', hAssEmpty⟩ := ipNativeCapEvolvedRel_configure_commit rel.1 hCfg
  obtain ⟨_, _, _, _, _, _, atIp⟩ := rel.1
  exact ⟨es₂, hCap',
    stack_configure_true_empty_routes atIp.inv.nativeBounds atIp.inv.shadowInv.owed hEmpty hCfg,
    fun _ => hAssEmpty⟩

/-! ### `call` (`maxSizes`, `pathTooBig`), `unblocked`, `wake`, `want` -/

theorem ipNativeCapEvolvedRel_call_maxSizes
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (now : U64) (query : U32 × U32 × U8)
    (rel : IpNativeCapEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ ans es, Ip.max_sizes4 (ipMem R MB) s now query = ok ans ∧
      IpNativeCapEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s (l ++ es)
        (h ++ [.above (.call (.maxSizes query)), .up (.answer (.sizes ans))]) ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  obtain ⟨ans, hansSh, hstepSh⟩ := ipNativeEvolvedInv_max_sizes4 now query atSt.inv.shadowInv atSt.aged
  have hans : Ip.max_sizes4 (ipMem R MB) s now query = ok ans :=
    sixLim_transport_read (f := fun s0 => Ip.max_sizes4 (ipMem R MB) s0 now query)
      (fun s0 x lim => ip_max_sizes4_sixLim (ipMem R MB) s0 now query x lim) hansSh
  have hstep : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q
      (.maxSizes ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩
        ans.1.val ans.2.val) st.q := (wholeStep_lift_six hstepSh st.q.six).2
  let ev : IpEvolvedEv :=
    .normal (.maxSizes ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩
      ans.1.val ans.2.val)
  have hRuns' := atSt.snoc_normal hstep (by simp [Whole.Ev.Reconfig])
  have hRunsInit' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) st :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
      hRuns'
  have hB : ipEvolvedBelow c₀ ev = [] := rfl
  have hA : ipEvolvedAbove c₀ ev = [Whole.FromTransport.maxSizes
      ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩] := rfl
  have hU : ipEvolvedUp c₀ ev = [.maxSizes ans.1.val ans.2.val] := rfl
  have hD : ipEvolvedDown c₀ ev = [] := rfl
  have hKept' : Kept r RfcFormIpReading.ipReading (l ++ [ev])
      (h ++ [.above (.call (.maxSizes query)), .up (.answer (.sizes ans))]) := by
    refine ⟨⟨st, hRunsInit'⟩, ?_, ?_, ?_, ?_⟩
    · simpa [tookBelow_append, tookBelow, r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps,
        hB, List.flatMap_append] using atSt.kept.below
    · simpa [tookAbove_append, tookAbove, RfcFormIpReading.ipReading, r, ipNativeEvolvedRfc,
        Machines.Rfc.ofSteps, hA, List.flatMap_append] using
        congrArg (· ++ [Whole.FromTransport.maxSizes
          ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩]) atSt.kept.above
    · simpa [Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil,
        r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hU, List.flatMap_append]
        using cap_forall₂_snoc atSt.kept.up (by simp [RfcFormIpReading.ipReading])
    · simpa [Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons, List.filterMap_nil,
        r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hD, List.flatMap_append] using atSt.kept.down
  have hAt : r.At (r.clock l now) [ev] := fun x hx _ ht => by
    simp only [List.mem_singleton] at hx; subst hx; cases ht
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  exact ⟨ans, [ev], hans, ⟨c, e4, e6, r4, r6, st, {
    cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq, routes4Eq := atSt.routes4Eq
    routes6Eq := atSt.routes6Eq, runs := hRuns', inv := atSt.inv, v6_entries := atSt.v6_entries
    kept := hKept'
    now_eq := by rw [atSt.now_eq, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero]
    aged := atSt.aged }⟩, hAt,
    ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.shadowInv.sound k r0 hm)
      hRunsInit' atSt.inv.shadowInv.heldNone (fun f hf => by rw [← hMtu]; exact atSt.inv.shadowInv.owedWire f hf) hAt⟩

theorem ipNativeCapEvolvedRel_call_pathTooBig
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (now : U64) (t : fictionet_interface_datagrams.TooBig)
    (rel : IpNativeCapEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, Ip.path_too_big (ipMem R MB) s now t = ok s' ∧
      s'.host.six = s.host.six ∧
      IpNativeCapEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es)
        (h ++ [.above (.call (.pathTooBig t)), .up (.answer .taken)]) ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, atSt.now_eq]
  let sSh := withShadowSix s e6
  obtain ⟨eff, _, htickPost⟩ := host_tick_val (ipMem R MB) sSh.host now
  have htick_ok := htickPost.run
  have heff_v : eff.val = max s.host.now.val (min now.val (U64.max - 1)) := htickPost.eff_val
  have htick_eq := htickPost.host_eq; subst htick_eq
  have heff_ge : s.host.now.val ≤ eff.val := by omega
  have heff_clk : eff.val = r.clock l now := by rw [hclk, heff_v]; omega
  have hnowMax : s.host.now.val < U64.max := atSt.inv.shadowInv.nowBelowMax
  have hinvT := atSt.inv.shadowInv.with_now heff_ge (by omega)
  have hnowT : min now.val (U64.max - 1) ≤ eff.val := by omega
  obtain ⟨k4, k6, qaSh, hStepASh, hInvA, hShapeA⟩ :=
    hinvT.age_step eff.val (by change st.q.aged ≤ eff.val; rw [atSt.aged]; exact heff_ge) (le_refl _)
  have htickT : Host.tick (ipMem R MB) { sSh.host with now := eff } now =
      ok (eff, { sSh.host with now := eff }) := by
    rw [host_tick_spec]
    have hng : ¬ (callNow now > eff) := fun hgt => by
      have h1 : eff.val < (callNow now).val := hgt; rw [callNow_val] at h1; omega
    simp [hng]
  have hsame : Ip.path_too_big (ipMem R MB) sSh now t =
      Ip.path_too_big (ipMem R MB) { sSh with host := { sSh.host with now := eff } } now t := by
    unfold Ip.path_too_big; rw [htick_ok, htickT]
  have hfam : ∃ sSh' qSh',
      Ip.path_too_big (ipMem R MB) { sSh with host := { sSh.host with now := eff } } now t = ok sSh' ∧
      sSh'.host.now = eff ∧
      Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices qaSh
        (.pathTooBig eff.val (RfcFormIpReading.ipReportOf t)) qSh' ∧
      IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 sSh' qSh' ∧ qSh'.reasm = qaSh.reasm ∧ qSh'.aged = qaSh.aged := by
    cases hdest : t.destination with
    | V4 d => exact ipNativeEvolvedInv_path_report_v4 now t d hdest hInvA (by rw [hShapeA]) hnowT
    | V6 d => exact ipNativeEvolvedInv_path_report_v6 now t d hdest hInvA (by rw [hShapeA]) hnowT
  obtain ⟨sSh', qSh', hrunT, hnowSh', hStepPSh, hInvSh', hreasm', haged'⟩ := hfam
  obtain ⟨s', hrunReal, hSix', hLim', hShEq'⟩ :=
    sixLim_transport_state (f := fun s0 => Ip.path_too_big (ipMem R MB) s0 now t)
      (fun s0 x lim => ip_path_too_big_sixLim (ipMem R MB) s0 now t x lim)
      (hsame.trans hrunT : Ip.path_too_big (ipMem R MB) (withShadowSix s e6) now t = ok sSh')
  have hnow' : s'.host.now = eff := by
    have : (withShadowSix s' e6).host.now = sSh'.host.now := congrArg (·.host.now) hShEq'
    exact this.trans hnowSh'
  have ⟨hQaSix, hStepA⟩ := wholeStep_lift_six hStepASh st.q.six
  have ⟨hQpSix, hStepP⟩ := wholeStep_lift_six hStepPSh st.q.six
  let qa := { qaSh with six := st.q.six }
  let q' := { qSh' with six := st.q.six }
  let eva : IpEvolvedEv := .normal (.age eff.val k4 k6)
  let evp : IpEvolvedEv := .normal (.pathTooBig eff.val (RfcFormIpReading.ipReportOf t))
  have hRunsA := atSt.snoc_normal hStepA (by simp [Whole.Ev.Reconfig])
  have hHostA : ({ st with q := qa } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 :=
    atSt.hostConfig_eq
  have hRunsP : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
      (l ++ [eva, evp]) { st with q := q' } := by
    rw [show l ++ [eva, evp] = (l ++ [eva]) ++ [evp] by simp]
    exact .snoc hRunsA ⟨q', (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 (by
      change Whole.Step (({ st with q := qa } : IpEvolvedState).hostConfig c₀) ipChoices qa _ q'
      rw [hHostA]; exact hStepP), rfl⟩
  have hRunsInit' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [eva, evp]) { st with q := q' } :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
      hRunsP
  have hInvCap' : IpNativeCapInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q' :=
    atSt.inv.of_shadowStep hSix' hLim' (hQpSix.trans hQaSix) (hShEq'.symm ▸ hInvSh')
  have hBa : ipEvolvedBelow c₀ eva = [] := rfl
  have hBp : ipEvolvedBelow c₀ evp = [] := rfl
  have hAa : ipEvolvedAbove c₀ eva = [] := rfl
  have hAp : ipEvolvedAbove c₀ evp = [.pathTooBig (RfcFormIpReading.ipReportOf t)] := rfl
  have hUa : ipEvolvedUp c₀ eva = [] := rfl
  have hUp : ipEvolvedUp c₀ evp = [.pathTaken] := rfl
  have hDa : ipEvolvedDown c₀ eva = [] := rfl
  have hDp : ipEvolvedDown c₀ evp = [] := rfl
  have hKept' : Kept r RfcFormIpReading.ipReading (l ++ [eva, evp])
      (h ++ [.above (.call (.pathTooBig t)), .up (.answer .taken)]) := by
    refine ⟨⟨_, hRunsInit'⟩, ?_, ?_, ?_, ?_⟩
    · simpa [tookBelow_append, tookBelow, r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps,
        hBa, hBp, List.flatMap_append] using atSt.kept.below
    · simpa [tookAbove_append, tookAbove, RfcFormIpReading.ipReading, r, ipNativeEvolvedRfc,
        Machines.Rfc.ofSteps, hAa, hAp, List.flatMap_append] using
        congrArg (· ++ [Whole.FromTransport.pathTooBig (RfcFormIpReading.ipReportOf t)]) atSt.kept.above
    · simpa [Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil,
        r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hUa, hUp, List.flatMap_append]
        using cap_forall₂_snoc atSt.kept.up (by simp [RfcFormIpReading.ipReading])
    · simpa [Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons, List.filterMap_nil,
        r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hDa, hDp, List.flatMap_append] using atSt.kept.down
  have hAt : r.At (r.clock l now) [eva, evp] := by
    intro x hx tx htx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> (
      change some eff.val = some tx at htx; injection htx with htx; omega)
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  exact ⟨s', [eva, evp], hrunReal, hSix', ⟨c, e4, e6, r4, r6, { st with q := q' }, {
    cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq, routes4Eq := atSt.routes4Eq
    routes6Eq := atSt.routes6Eq, runs := hRunsP, inv := hInvCap'
    v6_entries := by show ReasmV6Inv _ qSh'.reasm; rw [hreasm', hShapeA]; exact atSt.v6_entries
    kept := hKept'
    now_eq := by
      rw [show l ++ [eva, evp] = (l ++ [eva]) ++ [evp] by simp, IpLayerTop.latest_append,
        IpLayerTop.latest_append, latest_singleton_some _ _ eff.val rfl,
        latest_singleton_some _ _ eff.val rfl, ← atSt.now_eq, hnow']; omega
    aged := by show qSh'.aged = s'.host.now.val; rw [haged', hShapeA, hnow'] }⟩, hAt,
    ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.shadowInv.sound k r0 hm)
      hRunsInit' hInvSh'.heldNone (fun f hf => by rw [← hMtu]; exact hInvSh'.owedWire f hf) hAt⟩

theorem ipNativeCapEvolvedRel_unblocked_spec
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeCapEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    ∃ s', (ipTakes R MB).LayerInst.unblocked s = ok s' ∧
      s'.host.six = s.host.six ∧
      IpNativeCapEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s' l h := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  exact ⟨_, IpEffect.ip_unblocked_effect (ipMem R MB) s, rfl,
    c, e4, e6, r4, r6, st, { atSt with inv := atSt.inv.with_retry core.num.U64.MAX none }⟩

theorem ipNativeCapEvolvedRel_wake_spec
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeCapEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ w, (ipTakes R MB).LayerInst.wake s = ok w ∧
      (r.Recoverable l (r.latest l) → ∀ t, ¬ r.Recoverable l t → w.val ≠ U64.max ∧ w.val < t) := by
  intro r
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  obtain ⟨w, hw_ok, hrun⟩ := IpEffect.ip_wake_effect (ipMem R MB) s
    (let ⟨o, read, _⟩ := front_spec (ipMem R MB) s.host.icmp st.q.owed atSt.inv.shadowInv.owed; ⟨o, read⟩)
  refine ⟨w, hw_ok, fun hrec t hnot => ?_⟩
  obtain ⟨hlog, _⟩ := ipNativeEvolved_not_overdue_of_recoverable atSt.runsInit
    (fun k r0 hm _ => atSt.inv.shadowInv.sound k r0 hm) (r.latest l) hrec
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have hov : st.q.Overdue (st.hostConfig c₀) t := by
    by_contra hno
    exact hnot (ipNativeEvolved_recoverable_of_not_overdue atSt.runsInit hlog atSt.inv.shadowInv.heldNone
      (fun f hf => by rw [← hMtu]; exact atSt.inv.shadowInv.owedWire f hf) t hno)
  obtain ⟨k, r0, hm, _, hlt⟩ := hov
  rw [atSt.hostConfig_eq] at hlt
  obtain ⟨hle, hlt_max⟩ := ipNativeEvolvedInv_earliest_le_first_timeout atSt.inv.shadowInv (k, r0) hm
  change s.reasm.earliest.val ≤ r0.first + timeout (hostOf c e4 e6 st.groups4 st.groups6) k at hle
  change s.reasm.earliest.val < U64.max at hlt_max
  have hwe := hrun.le_earliest
  exact ⟨fun h => by omega, by omega⟩

theorem ipNativeCapEvolvedRel_want_of_header
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (now : U64) (rq : IpSend U32 Unit)
    (rel : IpNativeCapEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (header : ∃ o v, (ipTakes R MB).LayerInst.header s rq = ok (o, v)) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, (ipTakes R MB).LayerInst.want s now rq = ok s' ∧
      s'.host.six = s.host.six ∧
      IpNativeCapEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨o, v, header⟩ := header
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header _ _ _ = _ at header
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header at header
  obtain ⟨hd, rawHeader, _⟩ := Library.bind_ok_inv header
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  have rawHeaderSh : Host.header_for (ipMem R MB) (withShadowSix s e6).host rq = ok hd := by
    change Host.header_for (ipMem R MB) (withSixLimHost s.host _ _) rq = ok hd
    rw [host_header_for_sixLim]; exact rawHeader
  obtain ⟨sSh', wantedSh, frame⟩ :=
    ip_want_of_header (e4 := e4) (e6 := e6) (g4 := st.groups4) (g6 := st.groups6) (q := withShadowQSix st.q s.host.six e6)
      now rq atSt.inv.shadowInv.cfgEq atSt.inv.shadowInv.nowBelowMax atSt.inv.shadowInv.ident4Clock
      atSt.inv.shadowInv.ident4Deadline atSt.inv.shadowInv.pmtu4 ⟨_, rawHeaderSh⟩
  obtain ⟨s', wanted, hSix', hLim', hShEq'⟩ :=
    sixLim_transport_state (f := fun s0 => (ipTakes R MB).LayerInst.want s0 now rq)
      (fun s0 x lim => ip_layer_want_sixLim (ipMem R MB) s0 now rq x lim) wantedSh
  have hInvSh' : IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 sSh' (withShadowQSix st.q s.host.six e6) := by
    rcases frame with rfl | ⟨wake, deadline, bound, updated⟩
    · exact atSt.inv.shadowInv
    · rw [updated]
      exact { atSt.inv.shadowInv with
        pmax := atSt.inv.shadowInv.pmax.frame rfl rfl rfl
        routeCache := ⟨atSt.inv.shadowInv.routeCache.last4_empty, atSt.inv.shadowInv.routeCache.last6_valid⟩
        ident4Deadline := bound }
  have hnow' : s'.host.now = s.host.now := by
    have h1 : (withShadowSix s' e6).host.now = sSh'.host.now := congrArg (·.host.now) hShEq'
    rcases frame with rfl | ⟨_, _, _, updated⟩
    · exact h1
    · rw [updated] at h1; exact h1
  have hInvCap' : IpNativeCapInv c e4 e6 r4 r6 st.groups4 st.groups6 s' st.q :=
    atSt.inv.of_shadowStep (qSh' := withShadowQSix st.q s.host.six e6) hSix' hLim' rfl (hShEq'.symm ▸ hInvSh')
  exact ⟨s', [], wanted, hSix', by
      rw [List.append_nil]
      exact ⟨c, e4, e6, r4, r6, st, { atSt with
        inv := hInvCap', now_eq := by rw [hnow']; exact atSt.now_eq, aged := by rw [hnow']; exact atSt.aged }⟩,
    (fun _ member => by cases member), (fun recoverable => by simpa using recoverable)⟩

end CapCoreOps

end StackGlue.Poll
