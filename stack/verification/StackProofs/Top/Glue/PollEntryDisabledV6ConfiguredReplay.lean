import StackProofs.Top.Glue.PollConfigureDisabledV6Link
import StackProofs.Lemmas.TcpHandOff
import StackProofs.Lemmas.HeadlineResolution

/-! # Unconditional 5-stage `Stack.configure` replay, recoverability, handoff, and resolution for IPv6-disabled Ethernet

Builds on `PollEntryDisabledV6ConfiguredSpec` to prove:
1. Unconditional replay of all 5 Link stages of native `Stack.configure`
   (`configure_loop0`, `configure_loop1`, `set_ipv4_broadcasts`,
   `configure_loop2`, `configure_loop3`) into `DisabledV6EthConfigRel c₀` with
   zero clock-alignment premise, plus nested four-layer `ChainInv` hooks.
2. Clock alignment (`disabledV6EthConfig_clock_eq_max`), unconditional
   recoverability (`disabledV6EthConfig_recoverable_any`,
   `disabledV6EthConfig_onTime`), `MeetsRfc.unblocked`, and `MeetsRfc.wake`.
3. IPv6-free handoff (`disabledV6EthConfigRel_hands_v6_ok` for
   `ParametricJoinedBundle.hand₁`) and Link-IP `JoinResolution`
   (`disabledV6EthConfigRel_resolving_v6`, `disabledV6EthConfig_ip_resolution`
   for `ParametricJoinedBundle.resi`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerDisabledV6Eth LinkDriven LinkEffect

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

section ChainHooks

variable {L₂ U Ab' Ab'' Rq₂ Rq₃ Ur₂ Ur₃ Q₂ A₂ Q₃ A₃ KL₂ KNet KU : Type}
  {up : layer.Takes L₂ (fictionet_interface_packets.ToIp (Slice U8)) Ab'
    fictionet_interface_packets.Taken Ur₂ Rq₂ (fictionet_interface_packets.Frame U32)
    fictionet_interface_datagrams.SendRefusal KL₂}
  {netTakes : layer.Takes
    (layer.Chain StackDriven.LinkState L₂ Rq₂ (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal)
    (fictionet_interface_frames.Wire (Slice U8)) Ab' fictionet_interface_frames.Device
    Ur₂ Rq₂ fictionet_interface_frames.Device fictionet_interface_datagrams.SendRefusal KNet}
  {transTakes : layer.Takes U Ab' Ab'' Ur₂ Ur₃ Rq₃ Rq₂
    fictionet_interface_datagrams.SendRefusal KU}
  {I₂ : L₂ → List (Ev (fictionet_interface_packets.ToIp (Slice U8)) Ab' Rq₂ Ur₂
    (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken Q₂ A₂
    fictionet_interface_datagrams.SendRefusal) → Prop}
  {upperInv : U → List (Ev Ab' Ab'' Rq₃ Ur₃ Rq₂ Ur₂ Q₃ A₃
    fictionet_interface_datagrams.SendRefusal) → Prop}
  {ci : Q₂ → Bool} {ai : A₂ → Bool}

/-- Lift any unguarded `LinkRoutesCall` across the full nested four-layer `ChainInv`
under `DisabledV6EthConfigRel c₀`, leaving `H_outer` unchanged. -/
theorem chain_outer_disabledV6_linkRoutes_step {c₀ : _root_.Link.Calls.Config}
    {state : layer.Chain
      (layer.Chain StackDriven.LinkState L₂ Rq₂ (fictionet_interface_packets.Frame U32)
        fictionet_interface_datagrams.SendRefusal)
      U Rq₃ Rq₂ fictionet_interface_datagrams.SendRefusal}
    {link' : StackDriven.LinkState} {lc : LinkRoutesCall}
    {H_outer : List (Ev (fictionet_interface_frames.Wire (Slice U8)) Ab'' Rq₃ Ur₃
      fictionet_interface_frames.Device fictionet_interface_frames.Device Q₃ A₃
      fictionet_interface_datagrams.SendRefusal)}
    (inv : ChainInv netTakes transTakes
      (Unlessoned ci ai (ChainInv StackDriven.Prepare.linkTakes up
        (fun s h => ∃ g, DisabledV6EthConfigRel c₀ s g h) I₂))
      upperInv state H_outer)
    (hrun : applyLinkRoutesCall state.lower.lower lc = ok link') :
    ChainInv netTakes transTakes
      (Unlessoned ci ai (ChainInv StackDriven.Prepare.linkTakes up
        (fun s h => ∃ g, DisabledV6EthConfigRel c₀ s g h) I₂))
      upperInv { state with lower := { state.lower with lower := link' } } H_outer := by
  refine chain_outer_link_routes_step inv ?_
  rintro h₁ ⟨g₁, hrel⟩
  obtain ⟨link'', es₁, hrun', hrel'⟩ :=
    disabledV6EthConfig_linkRoutesStep c₀ state.lower.lower g₁ h₁ lc hrel
  cases Library.ok_inj (hrun.symm.trans hrun')
  exact ⟨g₁ ++ es₁, hrel'⟩

/-- Lift the full 5-stage Link half of native `Stack.configure` across the nested
four-layer `ChainInv` under `DisabledV6EthConfigRel c₀` (zero clock premise). -/
theorem chain_outer_stack_configure_disabledV6_link_step {R MB : Usize} {c₀ : _root_.Link.Calls.Config}
    {state : layer.Chain
      (layer.Chain StackDriven.LinkState L₂ Rq₂ (fictionet_interface_packets.Frame U32)
        fictionet_interface_datagrams.SendRefusal)
      U Rq₃ Rq₂ fictionet_interface_datagrams.SendRefusal}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {H_outer : List (Ev (fictionet_interface_frames.Wire (Slice U8)) Ab'' Rq₃ Ur₃
      fictionet_interface_frames.Device fictionet_interface_frames.Device Q₃ A₃
      fictionet_interface_datagrams.SendRefusal)}
    (hLinkEq : state.lower.lower = self.link)
    (inv : ChainInv netTakes transTakes
      (Unlessoned ci ai (ChainInv StackDriven.Prepare.linkTakes up
        (fun s h => ∃ g, DisabledV6EthConfigRel c₀ s g h) I₂))
      upperInv state H_outer)
    (hcfg : Stack.configure self addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out)) :
    ChainInv netTakes transTakes
      (Unlessoned ci ai (ChainInv StackDriven.Prepare.linkTakes up
        (fun s h => ∃ g, DisabledV6EthConfigRel c₀ s g h) I₂))
      upperInv { state with lower := { state.lower with lower := out.link } } H_outer := by
  refine chain_outer_link_routes_step inv ?_
  rintro h₁ ⟨g₁, hrel⟩
  rw [hLinkEq] at hrel
  obtain ⟨es₁, hrel', -, -, -, -⟩ := stack_configure_link_preserves_disabledV6EthConfigRel hcfg hrel
  exact ⟨g₁ ++ es₁, hrel'⟩

end ChainHooks

/-! ## Section 2: Recoverability, `unblocked`, `wake`, IPv6-free handoff, and `JoinResolution` -/

theorem disabledV6EthConfig_clock_eq_max {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {cs : LinkConfigState}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (inv : DisabledV6EthInv (effectiveConfig c₀ cs) s cs.state) (now : U64) :
    (linkConfigRfc c₀).clock l now = max s.now.val (min now.val (U64.max - 1)) := by
  have hclk : cs.state.arp.clock = s.now.val := inv.shadow.clock_eq
  simp only [Machines.Rfc.clock, Machines.callTime, ← linkConfigRuns_clock_eq_latest hrun, hclk]
  omega

private theorem drain_owedUp_steps_cfg {c : _root_.Link.Calls.Config} :
    ∀ (us : List _root_.Link.Calls.Up) (q : _root_.Link.Calls.State),
      q.nd.owedUp = us → (∀ a, q.nd.routers a = none) → q.nd.routerTold = none →
      ∃ q', Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) (us.map (fun u => .up u none)) q' ∧
        q' = { q with nd := { q.nd with owedUp := [] } } := by
  intro us
  induction us with
  | nil =>
    intro q hq _ _
    exact ⟨q, .nil rfl, by cases q with | mk _ _ _ nd0 _ => cases nd0; simp only at hq; subst hq; rfl⟩
  | cons u rest ih =>
    intro q hq empty told
    let q1 : _root_.Link.Calls.State := { q with nd := { q.nd with owedUp := rest } }
    have hst : _root_.Link.Calls.Step c q (.up u none) q1 := disabled_up_step empty told hq
    obtain ⟨q', hr', hq'⟩ := ih q1 rfl empty told
    refine ⟨q', ?_, by rw [hq']⟩
    simpa [List.singleton_append] using runs_append (runs_single hst) hr'

/-- Every state under `DisabledV6EthConfigRelBody` is `Recoverable` at any time `t`:
draining ARP replies and upward reports uses only untimed own events and reaches `Done`. -/
theorem disabledV6EthConfig_recoverable_any {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {cs : LinkConfigState}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (inv : DisabledV6EthInv (effectiveConfig c₀ cs) s cs.state) (t : Nat) :
    (linkConfigRfc c₀).Recoverable l t := by
  have henc := LinkLayerProgress.arp_owed_encodable_of_stateInv inv.shadow
  obtain ⟨ext1, hown1, htime1, hrun1⟩ :=
    LinkLayerProgress.drain_arp_owed (c := effectiveConfig c₀ cs)
      inv.shadow.bareIp_false cs.state.arp.owed.length cs.state rfl henc
  let q1 : _root_.Link.Calls.State := { cs.state with arp := { cs.state.arp with owed := [] } }
  obtain ⟨q2, hrun2, hq2⟩ := drain_owedUp_steps_cfg (c := effectiveConfig c₀ cs)
    q1.nd.owedUp q1 rfl inv.nd_empty.q_routers_none inv.router_told_none
  let ext : List _root_.Link.Calls.Ev := ext1 ++ q1.nd.owedUp.map (fun u => .up u none)
  refine ⟨ext.map LinkConfigEv.normal, ?_, ?_, { cs with state := q2 },
    linkConfigRuns_append_normal hrun (runs_append hrun1 hrun2), ?_⟩
  · intro e he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    rcases List.mem_append.mp he0 with h1 | h2
    · exact hown1 e0 h1
    · obtain ⟨u, -, rfl⟩ := List.mem_map.mp h2; exact ⟨rfl, rfl⟩
  · intro e he t' ht'
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    rcases List.mem_append.mp he0 with h1 | h2
    · have ht0 : (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e0 = some t' := ht'
      rw [htime1 e0 h1] at ht0; cases ht0
    · obtain ⟨u, -, rfl⟩ := List.mem_map.mp h2; cases ht'
  · subst hq2
    refine ⟨⟨rfl, ?_⟩, rfl, inv.q_missed_false, fun h => by rw [inv.q_ipv6_disabled] at h; cases h⟩
    intro ea hea
    exact inv.fresh ea hea

theorem disabledV6EthConfig_onTime {c₀ : _root_.Link.Calls.Config}
    {s' : StackDriven.LinkState} {l es : List LinkConfigEv} {cs' : LinkConfigState}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) (l ++ es) cs')
    (inv' : DisabledV6EthInv (effectiveConfig c₀ cs') s' cs'.state) (t t' : Nat) :
    Machines.Calls.OnTime (linkConfigRfc c₀) l es t t' :=
  fun _ => disabledV6EthConfig_recoverable_any hrun inv' t

/-- `MeetsRfc.unblocked` for `DisabledV6EthConfigRel c₀`. -/
theorem disabledV6EthConfigRel_unblocked_spec {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : DisabledV6EthConfigRel c₀ s l h) :
    ∃ s', linkLayer.unblocked s = ok s' ∧ DisabledV6EthConfigRel c₀ s' l h := by
  obtain ⟨cs, body⟩ := rel
  exact ⟨_, LinkEffect.unblocked_eq Mem s, cs,
    { runs := body.runs
      kept := body.kept
      inv := body.inv.mark .Never
        (body.inv.shadow.mark .Never (fun _ hn => nomatch hn) (fun _ hn => nomatch hn)) }⟩

/-- `MeetsRfc.wake` for `DisabledV6EthConfigRel c₀`. -/
theorem disabledV6EthConfigRel_wake_spec {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : DisabledV6EthConfigRel c₀ s l h) :
    ∃ w, linkLayer.wake s = ok w ∧
      ∀ (_ : w.val = U64.max) (t : Nat), ¬ (linkConfigRfc c₀).Recoverable l t → False := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨w, hw, -⟩ := LinkEffect.wake_effect Mem s
  exact ⟨w, hw, fun _ t hnot => absurd (disabledV6EthConfig_recoverable_any body.runs body.inv t) hnot⟩

private theorem linkConfigRuns_off {c₀ : _root_.Link.Calls.Config} (hc : c₀.deviceMtu < 1280)
    {l : List LinkConfigEv} {cs : LinkConfigState}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs) :
    LinkMtu.Off cs.state.nd := by
  induction hrun with
  | nil h0 => subst h0; exact LinkMtu.initial_off hc
  | @snoc _ _ _ ev _ hstep ih =>
    cases ev with
    | normal _ | directAddress4 _ | directRequest6 _ _ _ _ =>
      exact LinkMtu.step_off hstep.1 ih
    | directSetIpv4Broadcasts _ | directSetAddress _ => rw [hstep]; exact ih
    | directLearn4 _ _ _ => rw [hstep.2]; exact ih

/-- `ParametricJoinedBundle.hand₁` for `DisabledV6EthConfigRel c₀`: an IPv6-disabled
Ethernet link never hands an IPv6 packet up to IP (`LinkMtu.no_ipv6_up`), so
`StackTcpHandOff.linkV6Ok deviceMtu` holds unconditionally for any `deviceMtu`. -/
theorem disabledV6EthConfigRel_hands_v6_ok {c₀ : _root_.Link.Calls.Config}
    (deviceMtu : U32) :
    HandsOff (fun s h => ∃ l, DisabledV6EthConfigRel c₀ s l h)
      (StackTcpHandOff.linkV6Ok deviceMtu) := by
  rintro s h x ⟨l, cs, body⟩ mem b m rfl
  have hc : c₀.deviceMtu < 1280 := by
    change (effectiveConfig c₀ cs).deviceMtu < 1280
    rw [body.inv.device_mtu_eq]; exact body.inv.device_mtu_lt
  have hx : Told.record (fictionet_interface_packets.ToIp.Packet
      (fictionet_interface_packets.IpInput.Ipv6 b m)) ∈ ups h :=
    List.mem_filterMap.mpr ⟨_, mem, rfl⟩
  obtain ⟨u, hu, hr⟩ := LinkMtu.forall₂_mem_left body.kept.up hx
  change u = _ at hr
  subst hr
  obtain ⟨ev, hev, hue⟩ := List.mem_flatMap.mp hu
  obtain ⟨l₁, cs₁, cs₂, hrun₁, hst⟩ := LinkMtu.runs_mem body.runs hev
  cases ev with
  | normal e =>
    exact False.elim (LinkMtu.no_ipv6_up hst.1 (linkConfigRuns_off hc hrun₁) hue)
  | directAddress4 _ | directSetIpv4Broadcasts _ | directRequest6 _ _ _ _
  | directSetAddress _ | directLearn4 _ _ _ =>
    simp [linkConfigRfc, Machines.Rfc.ofSteps] at hue

/-- `Link.resolving_v6` preserves `DisabledV6EthConfigRel c₀` and appends the
optional resolution token. -/
theorem disabledV6EthConfigRel_resolving_v6 {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : DisabledV6EthConfigRel c₀ s l h)
    (request : fictionet_interface_packets.Frame U32) :
    ∃ token,
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 Mem s request =
        ok (token, s) ∧
      DisabledV6EthConfigRel c₀ s l (h ++ token.toList.map fun t => Ev.resolving t.val) := by
  obtain ⟨token, run, _⟩ := LinkEffect.resolving_v6_read s request
  refine ⟨token, run, ?_⟩
  cases token with
  | none => simpa using rel
  | some t =>
    obtain ⟨cs, body⟩ := rel
    have prior := body.kept
    refine ⟨cs, { body with kept := ⟨prior.allowed, ?_, ?_, ?_, ?_⟩ }⟩
    · simpa [tookBelow_append, tookBelow] using prior.below
    · simpa [tookAbove_append, tookAbove] using prior.above
    · simpa using prior.up
    · simpa using prior.down

/-- Link-IP `JoinResolution` (`ParametricJoinedBundle.resi`) for
`DisabledV6EthConfigRel c₀`. -/
theorem disabledV6EthConfig_ip_resolution
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c₀ : _root_.Link.Calls.Config)
    (hosts : FictionetSpec.Ip.Host.Whole.Hosts)
    (ipConfig : fictionet_layer_ip.Config) (addresses4 : List fictionet_layer_ip.Cidr4)
    (groups4 : List U32) (groups6 : List U128) (initial : FictionetSpec.Ip.Host.Whole.State → Prop)
    (okTime : U64 → Prop) :
    JoinResolution
      (fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple
        LinkLayerState.Mem)
      (fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
        mem)
      (fun s h => ∃ l, DisabledV6EthConfigRel c₀ s l h)
      (fun s h => ∃ l, IpLayerTop.IpRelHosts mem hosts ipConfig addresses4 groups4 groups6 initial s l h)
      okTime where
  takeFailed := by
    rintro s h related
    exact ⟨none, s, rfl, by simpa using related⟩
  failed := by
    rintro _ _ _ s h _ token _ _ _ ⟨l, related⟩
    exact ⟨s, rfl, l, related.record_failed token.val⟩
  resolving := by
    rintro s h request ⟨l, related⟩
    obtain ⟨token, read, after⟩ := disabledV6EthConfigRel_resolving_v6 related request
    exact ⟨token, s, read, l, after⟩
  waiting := by
    intro _ _ _ s next _ _ _ _ _ token _ _ deferred kept _ _ _
    obtain ⟨log, related⟩ := kept
    exact ⟨s, next, rfl, deferred, log, related.record_waiting token.val⟩

#print axioms chain_outer_disabledV6_linkRoutes_step
#print axioms chain_outer_stack_configure_disabledV6_link_step
#print axioms disabledV6EthConfig_clock_eq_max
#print axioms disabledV6EthConfig_recoverable_any
#print axioms disabledV6EthConfig_onTime
#print axioms disabledV6EthConfigRel_unblocked_spec
#print axioms disabledV6EthConfigRel_wake_spec
#print axioms disabledV6EthConfigRel_hands_v6_ok
#print axioms disabledV6EthConfigRel_resolving_v6
#print axioms disabledV6EthConfig_ip_resolution

end StackGlue.Poll
