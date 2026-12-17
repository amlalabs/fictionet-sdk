import StackProofs.Top.Glue.PollNativeRoutedLiftRefusedV4
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4Drop
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4Transport

/-! Routed upper refusal of a native IPv4 datagram and full whole IPv4 transport arrival. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Lift actual native IPv4 refusal of a datagram to the routed upper
observation and retained state at the reached clock. -/
theorem ipNativeRoutedAt_refused_v4_datagram
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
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
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (nonempty : 0 < dg.packet.length) (version : byteAt (wire dg.packet.val) 0 / 16 = 4)
    (hrefOf : refusal_of why = ok (some (dg, which)))
    (hAbv : tookAbove RfcFormIpReading.ipReading h [.above (.refusal why)] =
      [.handBack (wire dg.packet.val) (IpLayerV4.castOf dg.link)
        (match which with | .Protocol => .noTransport | .Port => .noPort)]) :
    ∃ s'' es',
      (ipTakes R MB).refused s now why = ok s'' ∧
      IpNativeRoutedRel c₀ e4₀ g4 g6 six₀ ctor s'' (l ++ es') (h ++ [.above (.refusal why)]) ∧
      (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now) es' ∧
      OnTime (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) l es'
        ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now)
        ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now) := by
  let mem := ipMem R MB
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, atSt.now_eq]
  obtain ⟨eff, _, htickPost⟩ := host_tick_val mem s.host now
  have htick_ok := htickPost.run
  have heff_v := htickPost.eff_val
  have htick_eq := htickPost.host_eq; subst htick_eq
  have heff_ge : s.host.now.val ≤ eff.val := by omega
  have heff_clk : eff.val = r.clock l now := by rw [hclk, heff_v]; omega
  have hinvT := atSt.inv.with_now heff_ge (by have := atSt.inv.nowBelowMax; omega)
  obtain ⟨host', owe, refused⟩ := native_v4_refused_routed hinvT eff dg.link dg.packet which
  let s' := { s with host := host' }
  let q0 := { st.q with owed := st.q.owed ++ owe }
  let st0 := { st with q := q0 }
  have clock : s'.host.now.val = eff.val := by
    change host'.now.val = eff.val
    rw [refused.now_kept]
  have inv' : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q0 := refused.inv
  obtain ⟨k4, k6, qa, hStepA, hInvA, hShapeA⟩ :=
    inv'.age_step eff.val (by change st.q.aged ≤ eff.val; rw [atSt.aged]; exact heff_ge)
      (by rw [clock])
  obtain ⟨b0, ver, nonEmptyRun, first, shift, verVal⟩ := ip_refused_version_ev dg.packet nonempty
  have ipv4 : ver ≠ 6#u8 := by
    intro ipv6
    rw [version, ipv6] at verVal
    cases verVal
  have hRefRun : (ipTakes R MB).refused s now why = ok s' :=
    ip_refused_step_ev s now eff _ host' why dg which b0 ver hrefOf htick_ok nonEmptyRun first shift
      (by simp only [ipv4, ↓reduceIte]; exact refused.run)
  let hb : HandBack := match which with | .Protocol => .noTransport | .Port => .noPort
  let eva : IpNativeRoutedEv := .evolved (.normal (.age eff.val k4 k6))
  let evr : IpNativeRoutedEv := .evolved (.normal (.handBack4 eff.val (wire dg.packet.val) (castOf dg.link) hb owe))
  have handBack : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q
      (.handBack4 eff.val (wire dg.packet.val) (castOf dg.link) hb owe) q0 := by
    cases which <;> exact (refused.plain (takenFor4_off (by rw [hinvT.cfgEq]; exact hinvT.anyIpOff) _))
  have hRunsR : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
      (l ++ [evr]) st0 := by
    refine atSt.runs.snoc ⟨q0, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 ?_, rfl⟩
    change Whole.Step (st.hostConfig c₀) ipChoices st.q _ q0
    rw [atSt.hostConfig_eq]
    exact handBack
  have hHost0 : st0.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
    rw [atSt.addrs4Eq]
    exact hostsOfConfig_now atSt.cfgBase inv'.six
  have hRunsA : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
      (l ++ [evr, eva]) { st with q := qa } := by
    rw [show l ++ [evr, eva] = (l ++ [evr]) ++ [eva] by simp]
    exact .snoc hRunsR ⟨qa, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 (by
      change Whole.Step (st0.hostConfig c₀) ipChoices q0 _ qa
      rw [hHost0]; exact hStepA), rfl⟩
  have hRunInitR : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ [evr, eva]) { st with q := qa } :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hRunsA
  have hKeptR : Kept r RfcFormIpReading.ipReading (l ++ [evr, eva]) (h ++ [.above (.refusal why)]) :=
    kept_native_routed_append hRunInitR atSt.kept
      (by simp [ipNativeRoutedBelow, ipEvolvedBelow, eva, evr, Whole.whole, Machines.Rfc.ofSteps, tookBelow])
      (by rw [hAbv]; simp [ipNativeRoutedAbove, ipEvolvedAbove, eva, evr, Whole.whole, Machines.Rfc.ofSteps, hb]; cases which <;> rfl)
      (by simp [ipNativeRoutedUp, ipEvolvedUp, eva, evr, Whole.whole, Machines.Rfc.ofSteps, ups])
      (by simp [ipNativeRoutedDown, ipEvolvedDown, eva, evr, Whole.whole, Machines.Rfc.ofSteps, downs])
  have hAtR : r.At (r.clock l now) [evr, eva] := by
    intro x hx tx htx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> (change some eff.val = some tx at htx; injection htx with htx; omega)
  exact ⟨s', [evr, eva], hRefRun,
    ⟨c, e4, e6, r4, r6, { st with q := qa }, {
      cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq, routes4Eq := atSt.routes4Eq, routes6Eq := atSt.routes6Eq
      runs := hRunsA, inv := hInvA
      clean6 := atSt.clean6.of_same_routes (by rw [hShapeA])
      v6_entries := by rw [hShapeA]; exact atSt.v6_entries, kept := hKeptR
      now_eq := by
        rw [clock]
        rw [show l ++ [evr, eva] = (l ++ [evr]) ++ [eva] by simp, IpLayerTop.latest_append, IpLayerTop.latest_append,
          latest_singleton_some _ _ eff.val rfl, latest_singleton_some _ _ eff.val rfl, ← atSt.now_eq]; omega
      aged := by rw [hShapeA]; exact clock.symm }⟩, hAtR,
    ipNativeRouted_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
      hRunInitR hInvA.heldNone (fun f hf => by rw [← hMtu]; exact hInvA.owedWire f hf) hAtR⟩

/-- Whole addressed IPv4 transport arrival across the routed native MTU range,
including the exact protocol and port refusal continuations. -/
theorem ipNativeRoutedAt_arrive_v4_transport
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (addressed : Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link))
    (whole : Whole4 (wire p.val)) (transport : v4Protocol (wire p.val) ≠ 1) :
    IpNativeRoutedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) := by
  obtain ⟨parsed, taken, info⟩ := ok_of_spec (taken_ingress_spec p)
  cases parsed with
  | none => exact ipNativeRoutedAt_arrive_v4_malformed now p link atSt taken
  | some header =>
    obtain ⟨dg, specific, interfaces, run, _, _, _, positive, version, arrived, atTime, onTime⟩ :=
      ipNativeRoutedAt_arrive_v4_transport_up now p link atSt header taken info.1 addressed whole transport
    refine ⟨.Up (.Upward (.Transport header.protocol dg)), s, run, trivial, Or.inl
      ⟨_, fun _ => ⟨c, e4, e6, r4, r6, st, arrived⟩, atTime, onTime, (fun impossible => by cases impossible), ?_⟩⟩
    intro up here why back
    have exactUp : up = .Upward (.Transport header.protocol dg) := (layer.Arrival.Up.inj here).symm
    subst up
    rcases back with rfl | ⟨pr, d, eqUp, rfl⟩
    · exact ipNativeRoutedAt_refused_v4_datagram now dg .Protocol
        (.Neither (.Upward (.Transport header.protocol dg))) arrived positive version rfl
        (by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
    · have same : dg = d := by injection eqUp with eqTransport; injection eqTransport with _ exactDatagram
      subst d
      exact ipNativeRoutedAt_refused_v4_datagram now dg .Port (.Refused ⟨dg⟩)
        arrived positive version rfl
        (by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])

end StackGlue.Poll
