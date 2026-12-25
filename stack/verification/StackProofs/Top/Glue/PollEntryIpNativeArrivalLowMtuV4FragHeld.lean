import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV4FragHeldSpec
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Core
import IpLayer.Lemmas.Redirect

/-! `Machines.Calls.HeldThen` for completed low-MTU (`c₀.mtu.val < 576`) IPv4
reassemblies (`V4HeldNative`) directly on `IpNativeEvolvedRel` against
`ipNativeEvolvedRfc` and `RfcFormIpReading.ipReading`, unconditional across
arbitrary live static routes `r4`/`r6`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section NativeLowMtuV4FragHeld

variable {R MB : Usize}

private theorem ip_held_refused_error_v4_low (s : StackDriven.IpState R MB)
    (pr : U8) (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    (ipTakes R MB).held_refused s (.Neither (.Upward (.Error pr e))) = ok none := by
  change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
    (ipMem R MB) s (.Neither (.Upward (.Error pr e))) = ok none
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
  simp only [refusal_of, bind_ok]

private theorem ip_held_refused_proto_v4_low (s : StackDriven.IpState R MB)
    (pr : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8)) :
    (ipTakes R MB).held_refused s (.Neither (.Upward (.Transport pr dg))) = ok (some .Protocol) := by
  change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
    (ipMem R MB) s (.Neither (.Upward (.Transport pr dg))) = ok (some .Protocol)
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
  simp only [refusal_of, bind_ok]; rfl

private theorem ip_held_refused_port_v4_low (s : StackDriven.IpState R MB)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8)) :
    (ipTakes R MB).held_refused s (.Refused ⟨dg⟩) = ok (some .Port) := by
  change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
    (ipMem R MB) s (.Refused ⟨dg⟩) = ok (some .Port)
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
  simp only [refusal_of, bind_ok]; rfl

/-- `Machines.Calls.HeldThen` for a completed low-MTU (`c₀.mtu.val < 576`) IPv4
reassembly (`V4HeldNative`) directly on `IpNativeEvolvedRel` against
`ipNativeEvolvedRfc` (unconditional across arbitrary live `r4`/`r6`). -/
theorem ipNativeEvolvedRel_heldThen_v4_of_lt_576
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (hlt : c₀.mtu.val < 576)
    (hcfgBase : c = { st.settings c₀ with gateway4 := st.gateway4, gateway6 := c.gateway6 })
    (haddrs4 : st.addrs4 = e4) (hroutes4 : st.routes4 = r4) (hroutes6 : st.routes6 = r6)
    (hruns : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) l st)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) st.q.reasm)
    (hkept : Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)
    (hnow_eq : s.host.now.val = (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest l)
    (hnow_ge : min now.val (U64.max - 1) ≤ s.host.now.val)
    (hd : V4HeldNative c e4 e6 r4 r6 st.groups4 st.groups6 s st.q)
    (plain4 : c.any_ip = false ∨ r4 = [])
    (places : IpPlaces six₀ s := by ip_places) :
    Machines.Calls.HeldThen (ipTakes R MB) (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀)
      RfcFormIpReading.ipBackUp (IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor) s l h now := by
  set r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
  have hMtu : c.mtu = c₀.mtu := by rw [hcfgBase]
  have hlt_c : c.mtu.val < 576 := by rw [hMtu]; exact hlt
  have hrun0 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ l st :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hruns
  have hclk_eq : r.clock l now = s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, ← hnow_eq]; omega
  let qRel : Whole.State := { st.q with reasm := st.q.reasm.filter (fun e => decide (e.1 ≠ hd.k)), held := none }
  have hflt : st.q.reasm.filter (fun e => !decide (e.1 = hd.k)) = st.q.reasm.filter (fun e => decide (e.1 ≠ hd.k)) := by
    congr 1
  obtain ⟨sRel, owe0, hrel_none, hinv_rel0, _, hsame0, _⟩ := v4_held_native_release_of_lt_576 (plain4 := plain4) hd hlt_c now none
  obtain ⟨hsRel_host, howe0_nil⟩ := hsame0 (Or.inl rfl)
  have hinv_rel : IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 sRel qRel := by simpa [howe0_nil, hflt] using hinv_rel0
  have hhc : st.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts; rw [haddrs4]; exact hostsOfConfig_now hcfgBase hinv_rel.six (hinv_rel.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 hcfgBase))) hinv_rel.loopback hinv_rel.timeout4
  have hinv6_rel : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) qRel.reasm :=
    fun k0 r0 hm hk0 => hinv6 k0 r0 (List.mem_filter.mp hm).1 hk0
  have hsound0 : ∀ k0 r0, (k0, r0) ∈ st.q.reasm → (¬ ∃ n z, Finished r0 n z) → IpLayerRuns.Sound r0 := by
    intro k0 r0 hm hunf
    by_cases hkeq : k0 = hd.k
    · subst hkeq
      have hpw := (ipNativeEvolvedRuns_specInv hrun0).1
      have hreq := pairwise_unique_val hpw hm hd.memQ
      subst hreq; exact False.elim (hunf ⟨hd.n, hd.z, hd.finished⟩)
    · exact hinv_rel.sound k0 r0 (List.mem_filter.mpr ⟨hm, decide_eq_true hkeq⟩)
  obtain ⟨ev_comp, u', hstep_comp, hcomp_bel, hcomp_abv, hcomp_up, hcomp_dwn, hcomp_tm, hcomp_reads, hru_comp⟩ :
      ∃ ev_comp u',
        Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q ev_comp qRel ∧
        ipEvolvedBelow c₀ (.normal ev_comp) = [] ∧ ipEvolvedAbove c₀ (.normal ev_comp) = [] ∧
        ipEvolvedUp c₀ (.normal ev_comp) = [u'] ∧ ipEvolvedDown c₀ (.normal ev_comp) = [] ∧
        (ipEvolvedTime c₀ (.normal ev_comp) = none ∨ ipEvolvedTime c₀ (.normal ev_comp) = some s.host.now.val) ∧
        ev_comp.readsIds4 = false ∧ ReadUp4 hd.u u' := by
    rcases hd.outcome with ⟨hpne, out, hrecv, pr, d, rfl, hru⟩ | ⟨hp1, hia, out, hri, ⟨pr, e, rfl, hru⟩, hans⟩
    · exact ⟨.completeReasm4 hd.k (wire hd.unit.val) (castOf hd.cast) (.transport pr d), .upward (.transport pr d),
        ⟨hd.r, hd.n, hd.z, hd.body, hd.code, hd.memQ, hd.kV4, hd.finished, hd.fitLimit, hd.reasmBody, hd.reasmEcn,
          hd.fullEq, hd.linkEq, hrecv, (fun h => hpne h.1), by simp [qRel, hd.heldEq]⟩,
        rfl, rfl, rfl, rfl, Or.inl rfl, rfl, hru⟩
    · obtain ⟨act, ha⟩ := hans s.host.now.val st.q.paths
      exact ⟨.completeReasmIcmp4 s.host.now.val hd.k (wire hd.unit.val) (castOf hd.cast) (.error pr e) act [],
        .upward (.error pr e),
        ⟨hd.r, hd.n, hd.z, hd.body, hd.code, hd.memQ, hd.kV4, hd.finished, hd.fitLimit, hd.reasmBody, hd.reasmEcn,
          hd.fullEq, hd.linkEq, hp1, hia.1, hri, st.q.paths, st.q.owed, ha, IpLayerRedirect.rerouted_refl _ _ _,
          by simp [qRel, hd.heldEq, RfcFormIpReading.ipHostChoices]⟩,
        rfl, rfl, rfl, rfl, Or.inr rfl, rfl, hru⟩
  have hstep_drop : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q
      (.releaseHeld s.host.now.val hd.k (some (wire hd.unit.val, castOf hd.cast))) qRel :=
    ⟨hd.heldEq, hd.r, hd.n, hd.z, st.q.paths, st.q.pmtu4, hd.memQ, hd.finished,
      by simp [RfcFormIpReading.ipHostChoices], by simp [RfcFormIpReading.ipHostChoices], by simp [qRel]⟩
  have hrun_comp : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
      (l ++ [.normal ev_comp]) { st with q := qRel } :=
    .snoc hruns (IpEvolvedStep.normal (Whole.not_setsHost_of_above_nil (H := hostsOfConfig c₀ c₀.gateway4 [] [] [] ⟨[], [], none, none⟩) (ch := ipChoices) hcomp_abv) qRel (Whole.not_reconfig_of_below_nil (H := hostsOfConfig c₀ c₀.gateway4 [] [] [] ⟨[], [], none, none⟩) (ch := ipChoices) hcomp_bel hcomp_abv)
      (by change Whole.Step (st.hostConfig c₀) ipChoices st.q ev_comp qRel; rw [hhc]; exact hstep_comp))
  have hrunInit_comp : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.normal ev_comp]) { st with q := qRel } :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun_comp
  have hnow_comp : sRel.host.now.val = r.latest (l ++ [.normal ev_comp]) := by
    rw [hsRel_host, IpLayerTop.latest_append, ← hnow_eq]
    rcases hcomp_tm with htn | hts
    · rw [latest_singleton_none r (.normal ev_comp) htn, Nat.max_zero]
    · rw [latest_singleton_some r (.normal ev_comp) s.host.now.val hts, Nat.max_self]
  constructor
  · -- Branch 1: dropped (`release s now none`)
    let evD : IpEvolvedEv := .normal (.releaseHeld s.host.now.val hd.k (some (wire hd.unit.val, castOf hd.cast)))
    have hrunD : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ [evD]) { st with q := qRel } :=
      .snoc hruns (IpEvolvedStep.normal id qRel (by intro hr; cases hr)
        (by change Whole.Step (st.hostConfig c₀) ipChoices st.q _ qRel; rw [hhc]; exact hstep_drop))
    have hrunInitD : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [evD]) { st with q := qRel } :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrunD
    have hkeptD : Kept r RfcFormIpReading.ipReading (l ++ [evD]) (h ++ [.released]) :=
      kept_native_evolved_append hrunInitD hkept rfl rfl (by simp [ups, evD, ipEvolvedUp, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [downs, evD, ipEvolvedDown, Whole.whole, Machines.Rfc.ofSteps])
    have hAtD : r.At (r.clock l now) [evD] := by
      intro x hx tx htx; simp at hx; subst hx; change some s.host.now.val = some tx at htx; injection htx with htx; omega
    have hnowD : r.latest (l ++ [evD]) ≤ sRel.host.now.val := by
      rw [hsRel_host, IpLayerTop.latest_append, latest_singleton_some r evD s.host.now.val rfl, ← hnow_eq, Nat.max_self]
    obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeEvolved_close_le (s' := sRel) (st' := { st with q := qRel })
      hrun0 hsound0 hcfgBase haddrs4 hroutes4 hroutes6
      hrunD hinv_rel hinv6_rel hkeptD hnowD hAtD (Or.inr (by rw [hsRel_host, hclk_eq]))
    exact ⟨sRel, es', hrel_none, ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩
  · -- Branch 2: `held = ok (some hd.u)`
    refine ⟨some hd.u, v4_held_native_held hd, fun x hx => ?_⟩
    injection hx with hx; subst hx
    have hkept_up : Kept r RfcFormIpReading.ipReading (l ++ [.normal ev_comp]) (h ++ [.up (.record hd.u)]) :=
      kept_native_evolved_append hrunInit_comp hkept
        (by simp [tookBelow, hcomp_bel]) (by simp [tookAbove, hcomp_abv])
        (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hcomp_up, ups, List.filterMap_cons, List.filterMap_nil, Machines.Calls.Ev.asUp]
            exact .cons (readUp4_to_reading hd.u u' hru_comp) .nil)
        (by simp [downs, hcomp_dwn])
    have hAt_comp : r.At (r.clock l now) [.normal ev_comp] := by
      intro y hy ty hty; simp at hy; subst hy
      change ipEvolvedTime c₀ (.normal ev_comp) = some ty at hty
      rcases hcomp_tm with htn | hts
      · rw [htn] at hty; cases hty
      · rw [hts] at hty; injection hty with hty; omega
    constructor
    · -- Accepted (`release s now none`)
      obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeEvolved_close_le (s' := sRel) (st' := { st with q := qRel })
        hrun0 hsound0 hcfgBase haddrs4 hroutes4 hroutes6
        hrun_comp hinv_rel hinv6_rel hkept_up (le_of_eq hnow_comp.symm) hAt_comp (Or.inr (by rw [hsRel_host, hclk_eq]))
      exact ⟨sRel, es', hrel_none, ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩
    · -- Refused (`release s now (some o)`)
      intro why hbu
      rcases hbu with rfl | ⟨pr, dg, hu_eq, rfl⟩
      · cases hu : hd.u with
        | ProbeDue _ _ =>
          exfalso; rcases hd.outcome with ⟨_, _, _, _, _, _, hru⟩ | ⟨_, _, _, _, ⟨_, _, _, hru⟩, _⟩ <;> rw [hu] at hru <;> exact hru
        | Upward up =>
          cases up with
          | Error pr e =>
            obtain ⟨sRel2, owe2, hrel_sn, hinv_rel20, _, hsame2, _⟩ := v4_held_native_release_of_lt_576 (plain4 := plain4) hd hlt_c now (some none)
            obtain ⟨hsRel2_host, howe2_nil⟩ := hsame2 (Or.inr rfl)
            have hinv_rel2 : IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 sRel2 qRel := by simpa [howe2_nil, hflt] using hinv_rel20
            let evE : IpEvolvedEv := .normal (.errorBack pr.val (RfcFormIpReading.ipErrorOf e))
            have hrun2a : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
                ((l ++ [.normal ev_comp]) ++ [evE]) { st with q := qRel } :=
              .snoc hrun_comp (IpEvolvedStep.normal id qRel (by intro hr; cases hr) rfl)
            have hrun2 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
                (l ++ [.normal ev_comp, evE]) { st with q := qRel } := by
              simpa [List.append_assoc] using hrun2a
            have hrunInit2 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ ((l ++ [.normal ev_comp]) ++ [evE]) { st with q := qRel } :=
              runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun2a
            have hkept2 : Kept r RfcFormIpReading.ipReading (l ++ [.normal ev_comp, evE])
                (h ++ [.up (.record hd.u), .above (.refusal (.Neither (.Upward (.Error pr e))))]) := by
              rw [show l ++ [.normal ev_comp, evE] = (l ++ [.normal ev_comp]) ++ [evE] by simp,
                  show h ++ [.up (.record hd.u), .above (.refusal (.Neither (.Upward (.Error pr e))))] =
                    (h ++ [.up (.record hd.u)]) ++ [.above (.refusal (.Neither (.Upward (.Error pr e))))] by simp]
              exact kept_native_evolved_append hrunInit2 hkept_up
                (by simp [tookBelow, evE, ipEvolvedBelow, Whole.whole, Machines.Rfc.ofSteps])
                (by simp [ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps, evE, tookAbove, RfcFormIpReading.ipReading])
                (by simp [ups, evE, ipEvolvedUp, Whole.whole, Machines.Rfc.ofSteps])
                (by simp [downs, evE, ipEvolvedDown, Whole.whole, Machines.Rfc.ofSteps])
            have hAt2 : r.At (r.clock l now) [.normal ev_comp, evE] := by
              intro y hy ty hty; simp at hy; rcases hy with rfl | rfl
              · exact hAt_comp _ (List.mem_singleton.mpr rfl) ty hty
              · cases hty
            have hnow2 : r.latest (l ++ [.normal ev_comp, evE]) ≤ sRel2.host.now.val := by
              rw [show l ++ [.normal ev_comp, evE] = (l ++ [.normal ev_comp]) ++ [evE] by simp,
                  IpLayerTop.latest_append, latest_singleton_none r evE rfl, Nat.max_zero, ← hnow_comp, hsRel_host, hsRel2_host]
            obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeEvolved_close_le (s' := sRel2) (st' := { st with q := qRel })
              hrun0 hsound0 hcfgBase haddrs4 hroutes4 hroutes6
              hrun2 hinv_rel2 hinv6_rel hkept2 hnow2 hAt2 (Or.inr (by rw [hsRel2_host, hclk_eq]))
            exact ⟨none, ip_held_refused_error_v4_low s pr e, sRel2, es', hrel_sn,
              by rw [hu] at atSt'; exact ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩
          | Transport pr dg =>
            obtain ⟨hw_dg, hcast_dg⟩ := hd.transportEq pr dg hu
            obtain ⟨sRel2, owe2, hrel_p, hinv_rel20, _, _, hrf_step⟩ := v4_held_native_release_of_lt_576 (plain4 := plain4) hd hlt_c now (some (some .Protocol))
            have hinv_rel2 : IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 sRel2 { qRel with owed := qRel.owed ++ owe2 } := by
              simpa [qRel, hflt] using hinv_rel20
            obtain ⟨hnow_rel2, hstep2⟩ := hrf_step .Protocol rfl
            have hnow_eq_clk : sRel2.host.now.val = r.clock l now := by rw [hnow_rel2, hclk_eq]; omega
            let evH : IpEvolvedEv := .normal (.handBack4 (r.clock l now) (wire hd.unit.val) (castOf hd.cast) .noTransport owe2)
            have hrun2a : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
                ((l ++ [.normal ev_comp]) ++ [evH]) { st with q := { qRel with owed := qRel.owed ++ owe2 } } :=
              .snoc hrun_comp (IpEvolvedStep.normal id _ (by intro hr; cases hr) (by
                change Whole.Step (st.hostConfig c₀) ipChoices qRel _ _
                rw [hhc, ← hnow_eq_clk]; exact hstep2))
            have hrun2 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
                (l ++ [.normal ev_comp, evH]) { st with q := { qRel with owed := qRel.owed ++ owe2 } } := by
              simpa [List.append_assoc] using hrun2a
            have hrunInit2 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ ((l ++ [.normal ev_comp]) ++ [evH])
                { st with q := { qRel with owed := qRel.owed ++ owe2 } } :=
              runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun2a
            have hkept2 : Kept r RfcFormIpReading.ipReading (l ++ [.normal ev_comp, evH])
                (h ++ [.up (.record hd.u), .above (.refusal (.Neither (.Upward (.Transport pr dg))))]) := by
              rw [show l ++ [.normal ev_comp, evH] = (l ++ [.normal ev_comp]) ++ [evH] by simp,
                  show h ++ [.up (.record hd.u), .above (.refusal (.Neither (.Upward (.Transport pr dg))))] =
                    (h ++ [.up (.record hd.u)]) ++ [.above (.refusal (.Neither (.Upward (.Transport pr dg))))] by simp]
              exact kept_native_evolved_append hrunInit2 hkept_up
                (by simp [tookBelow, evH, ipEvolvedBelow, Whole.whole, Machines.Rfc.ofSteps])
                (by simp [ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps, evH, tookAbove,
                      RfcFormIpReading.ipReading, hw_dg, hcast_dg, ipWire_eq_ev, ipCastOf_eq_ev])
                (by simp [ups, evH, ipEvolvedUp, Whole.whole, Machines.Rfc.ofSteps])
                (by simp [downs, evH, ipEvolvedDown, Whole.whole, Machines.Rfc.ofSteps])
            have hAt2 : r.At (r.clock l now) [.normal ev_comp, evH] := by
              intro y hy ty hty; simp at hy; rcases hy with rfl | rfl
              · exact hAt_comp _ (List.mem_singleton.mpr rfl) ty hty
              · change some (r.clock l now) = some ty at hty; injection hty with hty; exact hty.symm
            have hnow2 : r.latest (l ++ [.normal ev_comp, evH]) ≤ sRel2.host.now.val := by
              rw [show l ++ [.normal ev_comp, evH] = (l ++ [.normal ev_comp]) ++ [evH] by simp,
                  IpLayerTop.latest_append, latest_singleton_some r evH (r.clock l now) rfl,
                  ← hnow_comp, hsRel_host, ← hclk_eq, hnow_eq_clk, Nat.max_self]
            obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeEvolved_close_le (s' := sRel2)
              (st' := { st with q := { qRel with owed := qRel.owed ++ owe2 } })
              hrun0 hsound0 hcfgBase haddrs4 hroutes4 hroutes6
              hrun2 hinv_rel2 hinv6_rel hkept2 hnow2 hAt2 (Or.inr hnow_eq_clk)
            exact ⟨some .Protocol, ip_held_refused_proto_v4_low s pr dg, sRel2, es', hrel_p,
              by rw [hu] at atSt'; exact ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩
      · obtain ⟨hw_dg, hcast_dg⟩ := hd.transportEq pr dg hu_eq
        obtain ⟨sRel2, owe2, hrel_p, hinv_rel20, _, _, hrf_step⟩ := v4_held_native_release_of_lt_576 (plain4 := plain4) hd hlt_c now (some (some .Port))
        have hinv_rel2 : IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 sRel2 { qRel with owed := qRel.owed ++ owe2 } := by
          simpa [qRel, hflt] using hinv_rel20
        obtain ⟨hnow_rel2, hstep2⟩ := hrf_step .Port rfl
        have hnow_eq_clk : sRel2.host.now.val = r.clock l now := by rw [hnow_rel2, hclk_eq]; omega
        let evH : IpEvolvedEv := .normal (.handBack4 (r.clock l now) (wire hd.unit.val) (castOf hd.cast) .noPort owe2)
        have hrun2a : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
            ((l ++ [.normal ev_comp]) ++ [evH]) { st with q := { qRel with owed := qRel.owed ++ owe2 } } :=
          .snoc hrun_comp (IpEvolvedStep.normal id _ (by intro hr; cases hr) (by
            change Whole.Step (st.hostConfig c₀) ipChoices qRel _ _
            rw [hhc, ← hnow_eq_clk]; exact hstep2))
        have hrun2 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
            (l ++ [.normal ev_comp, evH]) { st with q := { qRel with owed := qRel.owed ++ owe2 } } := by
          simpa [List.append_assoc] using hrun2a
        have hrunInit2 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ ((l ++ [.normal ev_comp]) ++ [evH])
            { st with q := { qRel with owed := qRel.owed ++ owe2 } } :=
          runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun2a
        have hkept2 : Kept r RfcFormIpReading.ipReading (l ++ [.normal ev_comp, evH])
            (h ++ [.up (.record hd.u), .above (.refusal (.Refused ⟨dg⟩))]) := by
          rw [show l ++ [.normal ev_comp, evH] = (l ++ [.normal ev_comp]) ++ [evH] by simp,
              show h ++ [.up (.record hd.u), .above (.refusal (.Refused ⟨dg⟩))] =
                (h ++ [.up (.record hd.u)]) ++ [.above (.refusal (.Refused ⟨dg⟩))] by simp]
          exact kept_native_evolved_append hrunInit2 hkept_up
            (by simp [tookBelow, evH, ipEvolvedBelow, Whole.whole, Machines.Rfc.ofSteps])
            (by simp [ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps, evH, tookAbove,
                  RfcFormIpReading.ipReading, hw_dg, hcast_dg, ipWire_eq_ev, ipCastOf_eq_ev])
            (by simp [ups, evH, ipEvolvedUp, Whole.whole, Machines.Rfc.ofSteps])
            (by simp [downs, evH, ipEvolvedDown, Whole.whole, Machines.Rfc.ofSteps])
        have hAt2 : r.At (r.clock l now) [.normal ev_comp, evH] := by
          intro y hy ty hty; simp at hy; rcases hy with rfl | rfl
          · exact hAt_comp _ (List.mem_singleton.mpr rfl) ty hty
          · change some (r.clock l now) = some ty at hty; injection hty with hty; exact hty.symm
        have hnow2 : r.latest (l ++ [.normal ev_comp, evH]) ≤ sRel2.host.now.val := by
          rw [show l ++ [.normal ev_comp, evH] = (l ++ [.normal ev_comp]) ++ [evH] by simp,
              IpLayerTop.latest_append, latest_singleton_some r evH (r.clock l now) rfl,
              ← hnow_comp, hsRel_host, ← hclk_eq, hnow_eq_clk, Nat.max_self]
        obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeEvolved_close_le (s' := sRel2)
          (st' := { st with q := { qRel with owed := qRel.owed ++ owe2 } })
          hrun0 hsound0 hcfgBase haddrs4 hroutes4 hroutes6
          hrun2 hinv_rel2 hinv6_rel hkept2 hnow2 hAt2 (Or.inr hnow_eq_clk)
        exact ⟨some .Port, ip_held_refused_port_v4_low s dg, sRel2, es', hrel_p,
          ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩

end NativeLowMtuV4FragHeld

#print axioms ipNativeEvolvedRel_heldThen_v4_of_lt_576

end StackGlue.Poll
