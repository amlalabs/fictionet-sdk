import StackProofs.Top.Glue.PollAnyIpV6ArrivalEvent
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalHistory
import StackProofs.Top.Glue.PollNativeRoutedLiftRefusedV6

/-! Exact IPv6 upper refusal on the capacity-aware native relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The shadow state holds the addresses the state holds. -/
theorem IpNativeUnifiedAt.shadow_held
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    (withShadowQSix st.q s.host.six e6).six.held = st.q.six.held :=
  atSt.inv.six.held.symm

/-- Quiet-tail IPv6 handback (emitting only `IpEvQuiet` events). -/
theorem IpNativeUnifiedAt.refused_v6_datagram_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop} {l₀ : List IpNativeRoutedEv}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (which : Refused)
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom IpEvQuiet l₀ l)
    {address : Option U128}
    (taken : TakenAt6 st (hostOf c e4 e6 st.groups4 st.groups6) e6 s.host.now address)
    (sameClock : address.isSome = true → callTime now ≤ s.host.now.val)
    (nonempty : 0 < dg.packet.length) (version : byteAt (wire dg.packet.val) 0 / 16 = 6)
    (accepted : ∃ pr pos, Accepted6 (hostConfigTaking (hostOf c e4 e6 st.groups4 st.groups6) { v6 := address })
      (wire dg.packet.val) pr pos)
    (limit : limit6 (wire dg.packet.val) ≤ U32.max)
    (hrefOf : refusal_of why = ok (some (dg, which)))
    (hAbv : tookAbove RfcFormIpReading.ipReading h [.above (.refusal why)] =
      [.handBack (wire dg.packet.val) (IpLayerV4.castOf dg.link)
        (match which with | .Protocol => .noTransport | .Port => .noPort)]) :
    ∃ s'' es',
      (ipTakes R MB).refused s now why = ok s'' ∧
      s''.host.six = s.host.six ∧ s''.host.address_limits = s.host.address_limits ∧
      IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s'' (l ++ es') (h ++ [.above (.refusal why)]) ∧
      (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now) es' ∧
      OnTime (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) l es'
        ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now)
        ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now) := by
  let sSh := withShadowSix s e6
  let qSh := withShadowQSix st.q s.host.six e6
  let stSh : IpEvolvedState := { st with q := qSh }
  let mem := ipMem R MB
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, atSt.now_eq]
  obtain ⟨eff, _, htickPost⟩ := host_tick_val mem sSh.host now
  have htick_ok := htickPost.run
  have heff_v : eff.val = max s.host.now.val (min now.val (U64.max - 1)) := htickPost.eff_val
  have htick_eq := htickPost.host_eq; subst htick_eq
  have heff_ge : s.host.now.val ≤ eff.val := by omega
  have heff_clk : eff.val = r.clock l now := by rw [hclk, heff_v]; omega
  have bounded : s.host.now.val < U64.max := atSt.inv.shadowRouted.nowBelowMax
  have effBounded : eff.val < U64.max := by omega
  have hinvT := atSt.inv.shadowRouted.with_now heff_ge effBounded
  obtain ⟨host', owe, sg6, refused, route, handBack, inv', nextNow, redirect⟩ :=
    native_v6_refused_routed_taking taken.fits hinvT eff rfl dg.link dg.packet which accepted limit
  let sSh' := { sSh with host := host' }
  let q0 := { qSh.owe qSh.paths owe with errors6 := qSh.errors6 ++ (owe.map (fun _ => eff.val)).toList }
  let st0 := { st with q := q0 }
  have clock : sSh'.host.now.val = eff.val := congrArg (fun n : U64 => n.val) nextNow
  obtain ⟨k4, k6, qa, hStepA, hInvA, hShapeA⟩ :=
    inv'.age_step eff.val (by change st.q.aged ≤ eff.val; rw [atSt.aged]; exact heff_ge)
      (by rw [clock])
  obtain ⟨b0, ver, nonEmptyRun, first, shift, verVal⟩ := ip_refused_version_ev dg.packet nonempty
  have ipv6 : ver = 6#u8 := UScalar.eq_of_val_eq (verVal.trans version)
  have hRefRun : (ipTakes R MB).refused sSh now why = ok sSh' :=
    ip_refused_step_ev sSh now eff _ host' why dg which b0 ver hrefOf htick_ok nonEmptyRun first shift
      (by simp only [ipv6, ↓reduceIte]; exact refused)
  let hb : HandBack := match which with | .Protocol => .noTransport | .Port => .noPort
  let eva : IpNativeRoutedEv := .evolved (.normal (.age eff.val k4 k6))
  let wholeEv : Whole.Ev := .handBack6 eff.val (wire dg.packet.val) (castOf dg.link) hb owe
  let evr : IpNativeRoutedEv := arrivalEv6 wholeEv eff address sg6
  have timeR : ipNativeRoutedTime c₀ evr = some eff.val := arrivalEv6_time _ _ _ _
  have hStepR : IpNativeRoutedStep c₀ stSh evr st0 := by
    have hHostSh : stSh.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
      unfold stSh IpEvolvedState.hostConfig IpEvolvedState.hosts
      rw [atSt.addrs4Eq]
      exact hostsOfConfig_now atSt.cfgBase atSt.inv.shadowRouted.six (atSt.inv.shadowRouted.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 atSt.cfgBase))) atSt.inv.shadowRouted.loopback atSt.inv.shadowRouted.timeout4
    have here := taken.of_same (st' := stSh) rfl rfl atSt.shadow_held
    refine arrivalEv6_step (st := st) (q := qSh) (q' := q0) hHostSh (by simp [wholeEv, Whole.Ev.Reconfig])
      (.inr rfl) (fun _ => rfl) (fun d named => ?_) (fun gw selected => ?_) ?_
    · have same : eff = s.host.now := UScalar.eq_of_val_eq (by
        have := sameClock (by rw [named]; rfl)
        unfold callTime at this; omega)
      rw [same]; exact here.takes d named
    · rw [atSt.routes6Eq]
      exact route gw selected
    · cases which <;> exact handBack
  have hHost0 : st0.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
    rw [atSt.addrs4Eq]
    exact hostsOfConfig_now atSt.cfgBase inv'.six (inv'.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 atSt.cfgBase))) inv'.loopback inv'.timeout4
  have initial : Machines.Rfc.Runs (· = stSh) (IpNativeRoutedStep c₀) [] stSh := .nil rfl
  have handBackRun : Machines.Rfc.Runs (· = stSh) (IpNativeRoutedStep c₀) [evr] st0 := by
    simpa only [List.nil_append] using initial.snoc hStepR
  have run : Machines.Rfc.Runs (· = stSh) (IpNativeRoutedStep c₀)
      [evr, eva] { st with q := qa } := by
    exact .snoc handBackRun ⟨(IpEvolvedStep.normal id qa (by simp [Whole.Ev.Reconfig]) (by
      change Whole.Step (st0.hostConfig c₀) ipChoices q0 _ qa
      rw [hHost0]; exact hStepA)), IpEvolvedEv.noEnd4 rfl⟩
  obtain ⟨s', actual, six, limits, shadow⟩ := sixLim_transport_state
    (f := fun ip => (ipTakes R MB).refused ip now why)
    (fun ip configured limits => ip_takes_refused_sixLim mem ip now why configured limits) hRefRun
  have preserves : ∀ e ∈ [evr, eva], IpNativeRoutedEv.PreservesSix e := by
    intro e member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact arrivalEv6_preservesSix (by simp [wholeEv, Whole.Ev.Reconfig]) _ _ _
    · simp [eva, IpNativeRoutedEv.PreservesSix, IpEvolvedEv.PreservesSix, Whole.Ev.Reconfig]
  have redir : redirOf s'.host = redirOf s.host := by
    change redirOf (withShadowSix s' e6).host = redirOf sSh.host
    rw [shadow]
    exact redirect
  have hNow : s'.host.now.val = r.latest (l ++ [evr, eva]) := by
    change (withShadowSix s' e6).host.now.val = _
    rw [shadow, clock]
    rw [show l ++ [evr, eva] = (l ++ [evr]) ++ [eva] by simp, IpLayerTop.latest_append,
      IpLayerTop.latest_append, latest_singleton_some _ _ eff.val timeR,
      latest_singleton_some _ _ eff.val rfl, ← atSt.now_eq]
    omega
  have aged : qa.aged = s'.host.now.val := by
    change qa.aged = (withShadowSix s' e6).host.now.val
    rw [shadow, hShapeA]
    exact clock.symm
  have reached := atSt.of_routed_shadow_suffix (xs := [.above (.refusal why)])
    run preserves (by rwa [shadow]) six (ip_refused_keeps_six_fit actual).2.1 redir (by rw [hShapeA]; rfl)
    (by rw [hShapeA]; exact atSt.v6_entries) hNow aged
    (by rw [List.flatMap_cons, show ipNativeRoutedBelow c₀ evr = _ from arrivalEv6_below _ _ _ _]; simp [ipNativeRoutedBelow, ipEvolvedBelow, eva, wholeEv, Whole.whole, Machines.Rfc.ofSteps, tookBelow])
    (by rw [hAbv, List.flatMap_cons, show ipNativeRoutedAbove c₀ evr = _ from arrivalEv6_above _ _ _ _]; simp [ipNativeRoutedAbove, ipEvolvedAbove, eva, wholeEv, Whole.whole, Machines.Rfc.ofSteps, hb]; cases which <;> rfl)
    (by rw [List.flatMap_cons, show ipNativeRoutedUp c₀ evr = _ from arrivalEv6_up _ _ _ _]; simp [ipNativeRoutedUp, ipEvolvedUp, eva, wholeEv, Whole.whole, Machines.Rfc.ofSteps, ups])
    (by rw [List.flatMap_cons, show ipNativeRoutedDown c₀ evr = _ from arrivalEv6_down _ _ _ _]; simp [ipNativeRoutedDown, ipEvolvedDown, eva, wholeEv, Whole.whole, Machines.Rfc.ofSteps, downs])
  have timed : r.At (r.clock l now) [evr, eva] := by
    intro e member t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · rw [show r.time evr = some eff.val from timeR] at ht; injection ht; omega
    · change some eff.val = some t at ht; injection ht; omega
  exact ⟨s', [evr, eva], actual, six, limits,
    ⟨⟨c, e4, e6, r4, r6, _, reached⟩, htail.append fun e he => ipEvQuiet_of_preservesSix (preserves e he)⟩, timed,
    ipNativeRouted_onTime_of_runs atSt.runsInit
      (fun k re hm _ => atSt.inv.shadowRouted.sound k re hm) reached.runsInit hInvA.heldNone
      (fun f hf => by rw [← hMtu]; exact hInvA.owedWire f hf) timed⟩

/-- Actual IPv6 handback, including native protocol or port refusal,
the routed handback and age order, and the original IPv6 capacity. The host
that accepted the datagram may have taken its address in, at the same clock. -/
theorem IpNativeUnifiedAt.refused_v6_datagram
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (which : Refused)
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    {address : Option U128}
    (taken : TakenAt6 st (hostOf c e4 e6 st.groups4 st.groups6) e6 s.host.now address)
    (sameClock : address.isSome = true → callTime now ≤ s.host.now.val)
    (nonempty : 0 < dg.packet.length) (version : byteAt (wire dg.packet.val) 0 / 16 = 6)
    (accepted : ∃ pr pos, Accepted6 (hostConfigTaking (hostOf c e4 e6 st.groups4 st.groups6) { v6 := address })
      (wire dg.packet.val) pr pos)
    (limit : limit6 (wire dg.packet.val) ≤ U32.max)
    (hrefOf : refusal_of why = ok (some (dg, which)))
    (hAbv : tookAbove RfcFormIpReading.ipReading h [.above (.refusal why)] =
      [.handBack (wire dg.packet.val) (IpLayerV4.castOf dg.link)
        (match which with | .Protocol => .noTransport | .Port => .noPort)]) :
    ∃ s'' es',
      (ipTakes R MB).refused s now why = ok s'' ∧
      s''.host.six = s.host.six ∧ s''.host.address_limits = s.host.address_limits ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s'' (l ++ es') (h ++ [.above (.refusal why)]) ∧
      (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now) es' ∧
      OnTime (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) l es'
        ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now)
        ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now) :=
  let ⟨s'', es', h1, h2, h3, h4, h5, h6⟩ :=
    atSt.refused_v6_datagram_quiet (l₀ := l) now dg which why (.refl) taken sameClock nonempty version accepted limit hrefOf hAbv
  ⟨s'', es', h1, h2, h3, h4.1, h5, h6⟩

end StackGlue.Poll
