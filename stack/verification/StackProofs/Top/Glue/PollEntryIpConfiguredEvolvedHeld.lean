import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRefuse
import IpLayer.Lemmas.Redirect

/-! `Machines.Calls.HeldThen` for completed IPv4 (`V4HeldEvolved`) and IPv6
(`V6HeldEvolved`) reassemblies directly on `IpEvolvedRel` against `ipEvolvedRfc`
and `RfcFormIpReading.ipReading`, unconditional across arbitrary live static
routes `r4`/`r6`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvedHeld

variable {R MB : Usize}

private theorem ev_latest_none
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    (ev : IpEvolvedEv) (h : ipEvolvedTime c₀ ev = none) :
    (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest [ev] = 0 := by
  simp [Machines.Rfc.latest, ipEvolvedRfc, Machines.Rfc.ofSteps, h]

private theorem ev_latest_some
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    (ev : IpEvolvedEv) (t : Nat) (h : ipEvolvedTime c₀ ev = some t) :
    (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest [ev] = t := by
  simp [Machines.Rfc.latest, ipEvolvedRfc, Machines.Rfc.ofSteps, h]

private theorem ip_held_refused_error (s : StackDriven.IpState R MB)
    (pr : U8) (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    (IpTakesEvolved R MB).held_refused s (.Neither (.Upward (.Error pr e))) = ok none := by
  change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
    (StackEffect.Tx.ipMem R MB) s (.Neither (.Upward (.Error pr e))) = ok none
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
  simp only [refusal_of, bind_ok]

private theorem ip_held_refused_proto (s : StackDriven.IpState R MB)
    (pr : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8)) :
    (IpTakesEvolved R MB).held_refused s (.Neither (.Upward (.Transport pr dg))) = ok (some .Protocol) := by
  change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
    (StackEffect.Tx.ipMem R MB) s (.Neither (.Upward (.Transport pr dg))) = ok (some .Protocol)
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
  simp only [refusal_of, bind_ok]; rfl

private theorem ip_held_refused_port (s : StackDriven.IpState R MB)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8)) :
    (IpTakesEvolved R MB).held_refused s (.Refused ⟨dg⟩) = ok (some .Port) := by
  change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
    (StackEffect.Tx.ipMem R MB) s (.Refused ⟨dg⟩) = ok (some .Port)
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
  simp only [refusal_of, bind_ok]; rfl

/-- `Machines.Calls.HeldThen` for a completed IPv4 reassembly (`V4HeldEvolved`)
directly on `IpEvolvedRel` against `ipEvolvedRfc` (unconditional across any `r4`/`r6`). -/
theorem ipEvolvedRel_heldThen_v4
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64)
    (hcfgBase : c = { st.settings c₀ with gateway4 := st.gateway4, gateway6 := c.gateway6 })
    (haddrs4 : st.addrs4 = e4) (hroutes4 : st.routes4 = r4) (hroutes6 : st.routes6 = r6)
    (hruns : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) l st)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) st.q.reasm)
    (hkept : Kept (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)
    (hnow_eq : s.host.now.val = (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest l)
    (hnow_ge : min now.val (U64.max - 1) ≤ s.host.now.val)
    (hd : V4HeldEvolved c e4 e6 r4 r6 st.groups4 st.groups6 s st.q)
    (plain4 : c.any_ip = false ∨ r4 = [])
    (places : IpPlaces six₀ s := by ip_places) :
    Machines.Calls.HeldThen (IpTakesEvolved R MB) (ipEvolvedRfc c₀ e4₀ g4 g6 six₀)
      RfcFormIpReading.ipBackUp (IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor) s l h now := by
  set r := ipEvolvedRfc c₀ e4₀ g4 g6 six₀
  have hrun0 : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ l st :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hruns
  have hclk_eq : r.clock l now = s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, ← hnow_eq]; omega
  have hhc : st.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    obtain ⟨s0, _, _, hinv0, _, _, _⟩ := v4_held_evolved_release (plain4 := plain4) hd now none
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts; rw [haddrs4]; exact hostsOfConfig_now hcfgBase hinv0.six (hinv0.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 hcfgBase))) hinv0.loopback hinv0.timeout4
  let qRel : Whole.State := { st.q with reasm := st.q.reasm.filter (fun e => decide (e.1 ≠ hd.k)), held := none }
  have hflt : st.q.reasm.filter (fun e => !decide (e.1 = hd.k)) = st.q.reasm.filter (fun e => decide (e.1 ≠ hd.k)) := by
    congr 1
  obtain ⟨sRel, owe0, hrel_none, hinv_rel0, _, hsame0, _⟩ := v4_held_evolved_release (plain4 := plain4) hd now none
  obtain ⟨hsRel_host, howe0_nil⟩ := hsame0 (Or.inl rfl)
  have hinv_rel : IpEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 sRel qRel := by simpa [howe0_nil, hflt] using hinv_rel0
  have hinv6_rel : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) qRel.reasm :=
    fun k0 r0 hm hk0 => hinv6 k0 r0 (List.mem_filter.mp hm).1 hk0
  have hsound0 : ∀ k0 r0, (k0, r0) ∈ st.q.reasm → (¬ ∃ n z, Finished r0 n z) → IpLayerRuns.Sound r0 := by
    intro k0 r0 hm hunf
    by_cases hkeq : k0 = hd.k
    · subst hkeq
      have hpw := (ipEvolvedRuns_specInv hrun0).1
      have hreq := pairwise_unique_val hpw hm hd.memQ
      subst hreq; exact False.elim (hunf ⟨hd.n, hd.z, hd.finished⟩)
    · exact hinv_rel.sound k0 r0 (List.mem_filter.mpr ⟨hm, decide_eq_true hkeq⟩)
  -- Build the completion event `ev_comp` for `V4HeldEvolved`:
  obtain ⟨ev_comp, u', hstep_comp, hcomp_bel, hcomp_abv, hcomp_up, hcomp_dwn, hcomp_tm, hru_comp⟩ :
      ∃ ev_comp u',
        Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q ev_comp qRel ∧
        ipEvolvedBelow c₀ (.normal ev_comp) = [] ∧ ipEvolvedAbove c₀ (.normal ev_comp) = [] ∧
        ipEvolvedUp c₀ (.normal ev_comp) = [u'] ∧ ipEvolvedDown c₀ (.normal ev_comp) = [] ∧
        (ipEvolvedTime c₀ (.normal ev_comp) = none ∨ ipEvolvedTime c₀ (.normal ev_comp) = some s.host.now.val) ∧
        ReadUp4 hd.u u' := by
    rcases hd.outcome with ⟨hpne, out, hrecv, pr, d, rfl, hru⟩ | ⟨hp1, hia, out, hri, ⟨pr, e, rfl, hru⟩, hans⟩
    · exact ⟨.completeReasm4 hd.k (wire hd.unit.val) (castOf hd.cast) (.transport pr d), .upward (.transport pr d),
        ⟨hd.r, hd.n, hd.z, hd.body, hd.code, hd.memQ, hd.kV4, hd.finished, hd.fitLimit, hd.reasmBody, hd.reasmEcn,
          hd.fullEq, hd.linkEq, hrecv, (fun h => hpne h.1), by simp [qRel, hd.heldEq]⟩,
        rfl, rfl, rfl, rfl, Or.inl rfl, hru⟩
    · obtain ⟨act, ha⟩ := hans s.host.now.val st.q.paths
      exact ⟨.completeReasmIcmp4 s.host.now.val hd.k (wire hd.unit.val) (castOf hd.cast) (.error pr e) act [],
        .upward (.error pr e),
        ⟨hd.r, hd.n, hd.z, hd.body, hd.code, hd.memQ, hd.kV4, hd.finished, hd.fitLimit, hd.reasmBody, hd.reasmEcn,
          hd.fullEq, hd.linkEq, hp1, hia.1, hri, st.q.paths, st.q.owed, ha, IpLayerRedirect.rerouted_refl _ _ _,
          by simp [qRel, hd.heldEq, RfcFormIpReading.ipHostChoices]⟩,
        rfl, rfl, rfl, rfl, Or.inr rfl, hru⟩
  have hstep_drop : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q
      (.releaseHeld s.host.now.val hd.k (some (wire hd.unit.val, castOf hd.cast))) qRel := by
    refine ⟨hd.heldEq, hd.r, hd.n, hd.z, st.q.paths, st.q.pmtu4, hd.memQ, hd.finished,
      ?_, ?_, by simp [qRel]⟩
    · simp [RfcFormIpReading.ipHostChoices]
    · simp [RfcFormIpReading.ipHostChoices]
  have hrun_comp : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
      (l ++ [.normal ev_comp]) { st with q := qRel } :=
    .snoc hruns (IpEvolvedStep.normal (Whole.not_setsHost_of_above_nil hcomp_abv) qRel (Whole.not_reconfig_of_below_nil (H := hostsOfConfig c₀ c₀.gateway4 [] [] [] ⟨[], [], none, none⟩) (ch := ipChoices) hcomp_bel hcomp_abv)
      (by change Whole.Step (st.hostConfig c₀) ipChoices st.q ev_comp qRel; rw [hhc]; exact hstep_comp))
  have hrunInit_comp : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.normal ev_comp]) { st with q := qRel } :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun_comp
  have hnow_comp : sRel.host.now.val = r.latest (l ++ [.normal ev_comp]) := by
    rw [hsRel_host, IpLayerTop.latest_append, ← hnow_eq]
    rcases hcomp_tm with htn | hts
    · rw [ev_latest_none _ htn]; simp
    · rw [ev_latest_some _ _ hts, Nat.max_self]
  constructor
  · -- Branch 1: dropped (`release s now none`)
    let evD : IpEvolvedEv := .normal (.releaseHeld s.host.now.val hd.k (some (wire hd.unit.val, castOf hd.cast)))
    have hrunD : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ [evD]) { st with q := qRel } :=
      .snoc hruns (IpEvolvedStep.normal id qRel (by intro hr; cases hr)
        (by change Whole.Step (st.hostConfig c₀) ipChoices st.q _ qRel; rw [hhc]; exact hstep_drop))
    have hrunInitD : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [evD]) { st with q := qRel } :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrunD
    have hkeptD := ipEvolved_kept_snoc (xs := [.released]) hrunInitD hkept
      rfl rfl .nil .nil
    have hAtD : r.At (r.clock l now) [evD] := by
      intro x hx tx htx; simp at hx; subst hx; change some s.host.now.val = some tx at htx; injection htx with htx; omega
    have hnowD : sRel.host.now.val = r.latest (l ++ [evD]) := by
      rw [hsRel_host, IpLayerTop.latest_append, ev_latest_some _ s.host.now.val rfl, ← hnow_eq, Nat.max_self]
    obtain ⟨es', st'', atSt', hAt', hOn'⟩ := ipEvolved_close (s' := sRel) (st' := { st with q := qRel })
      hrun0 hsound0 hcfgBase haddrs4 hroutes4 hroutes6
      hrunD hinv_rel hinv6_rel hkeptD hnowD hAtD (Or.inr (by rw [hsRel_host, hclk_eq]))
    exact ⟨sRel, es', hrel_none, ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩
  · -- Branch 2: `held = ok (some hd.u)`
    refine ⟨some hd.u, v4_held_evolved_held hd, fun x hx => ?_⟩
    injection hx with hx; subst hx
    have hkept_up := ipEvolved_kept_snoc (xs := [.up (.record hd.u)]) hrunInit_comp hkept
      (by rw [hcomp_bel]; rfl) (by rw [hcomp_abv]; rfl)
      (by rw [hcomp_up]; exact .cons (readUp4_to_reading hd.u u' hru_comp) .nil)
      (by rw [hcomp_dwn]; exact .nil)
    have hAt_comp : r.At (r.clock l now) [.normal ev_comp] := by
      intro y hy ty hty; simp at hy; subst hy
      change ipEvolvedTime c₀ (.normal ev_comp) = some ty at hty
      rcases hcomp_tm with htn | hts
      · rw [htn] at hty; cases hty
      · rw [hts] at hty; injection hty with hty; omega
    constructor
    · -- Accepted (`release s now none`)
      obtain ⟨es', st'', atSt', hAt', hOn'⟩ := ipEvolved_close (s' := sRel) (st' := { st with q := qRel })
        hrun0 hsound0 hcfgBase haddrs4 hroutes4 hroutes6
        hrun_comp hinv_rel hinv6_rel hkept_up hnow_comp hAt_comp (Or.inr (by rw [hsRel_host, hclk_eq]))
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
            obtain ⟨sRel2, owe2, hrel_sn, hinv_rel20, _, hsame2, _⟩ := v4_held_evolved_release (plain4 := plain4) hd now (some none)
            obtain ⟨hsRel2_host, howe2_nil⟩ := hsame2 (Or.inr rfl)
            have hinv_rel2 : IpEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 sRel2 qRel := by simpa [howe2_nil, hflt] using hinv_rel20
            let evE : IpEvolvedEv := .normal (.errorBack pr.val (RfcFormIpReading.ipErrorOf e))
            have hrun2a : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
                ((l ++ [.normal ev_comp]) ++ [evE]) { st with q := qRel } :=
              .snoc hrun_comp (IpEvolvedStep.normal id qRel (by intro hr; cases hr) rfl)
            have hrun2 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
                (l ++ [.normal ev_comp, evE]) { st with q := qRel } := by
              simpa [List.append_assoc] using hrun2a
            have hrunInit2 : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ ((l ++ [.normal ev_comp]) ++ [evE]) { st with q := qRel } :=
              runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun2a
            have hkept2 : Kept r RfcFormIpReading.ipReading (l ++ [.normal ev_comp, evE])
                (h ++ [.up (.record hd.u), .above (.refusal (.Neither (.Upward (.Error pr e))))]) := by
              rw [show l ++ [.normal ev_comp, evE] = (l ++ [.normal ev_comp]) ++ [evE] by simp,
                  show h ++ [.up (.record hd.u), .above (.refusal (.Neither (.Upward (.Error pr e))))] =
                    (h ++ [.up (.record hd.u)]) ++ [.above (.refusal (.Neither (.Upward (.Error pr e))))] by simp]
              exact ipEvolved_kept_snoc hrunInit2 hkept_up rfl
                (by simp [ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps, evE, tookAbove, RfcFormIpReading.ipReading])
                .nil .nil
            have hAt2 : r.At (r.clock l now) [.normal ev_comp, evE] := by
              intro y hy ty hty; simp at hy; rcases hy with rfl | rfl
              · exact hAt_comp _ (List.mem_singleton.mpr rfl) ty hty
              · cases hty
            have hnow2 : sRel2.host.now.val = r.latest (l ++ [.normal ev_comp, evE]) := by
              rw [show l ++ [.normal ev_comp, evE] = (l ++ [.normal ev_comp]) ++ [evE] by simp,
                  IpLayerTop.latest_append, ev_latest_none _ rfl, Nat.max_zero, ← hnow_comp, hsRel_host, hsRel2_host]
            obtain ⟨es', st'', atSt', hAt', hOn'⟩ := ipEvolved_close (s' := sRel2) (st' := { st with q := qRel })
              hrun0 hsound0 hcfgBase haddrs4 hroutes4 hroutes6
              hrun2 hinv_rel2 hinv6_rel hkept2 hnow2 hAt2 (Or.inr (by rw [hsRel2_host, hclk_eq]))
            exact ⟨none, ip_held_refused_error s pr e, sRel2, es', hrel_sn,
              by rw [hu] at atSt'; exact ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩
          | Transport pr dg =>
            obtain ⟨hw_dg, hcast_dg⟩ := hd.transportEq pr dg hu
            obtain ⟨sRel2, owe2, hrel_p, hinv_rel20, _, _, hrf_step⟩ := v4_held_evolved_release (plain4 := plain4) hd now (some (some .Protocol))
            have hinv_rel2 : IpEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 sRel2 { qRel with owed := qRel.owed ++ owe2 } := by
              simpa [qRel, hflt] using hinv_rel20
            obtain ⟨hnow_rel2, hstep2⟩ := hrf_step .Protocol rfl
            have hnow_eq_clk : sRel2.host.now.val = r.clock l now := by rw [hnow_rel2, hclk_eq]; omega
            let evH : IpEvolvedEv := .normal (.handBack4 (r.clock l now) (wire hd.unit.val) (castOf hd.cast) .noTransport owe2)
            have hrun2a : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
                ((l ++ [.normal ev_comp]) ++ [evH]) { st with q := { qRel with owed := qRel.owed ++ owe2 } } :=
              .snoc hrun_comp (IpEvolvedStep.normal id _ (by intro hr; cases hr) (by
                change Whole.Step (st.hostConfig c₀) ipChoices qRel _ _
                rw [hhc, ← hnow_eq_clk]; simpa [qRel, hflt] using hstep2))
            have hrun2 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
                (l ++ [.normal ev_comp, evH]) { st with q := { qRel with owed := qRel.owed ++ owe2 } } := by
              simpa [List.append_assoc] using hrun2a
            have hrunInit2 : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ ((l ++ [.normal ev_comp]) ++ [evH])
                { st with q := { qRel with owed := qRel.owed ++ owe2 } } :=
              runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun2a
            have hkept2 : Kept r RfcFormIpReading.ipReading (l ++ [.normal ev_comp, evH])
                (h ++ [.up (.record hd.u), .above (.refusal (.Neither (.Upward (.Transport pr dg))))]) := by
              rw [show l ++ [.normal ev_comp, evH] = (l ++ [.normal ev_comp]) ++ [evH] by simp,
                  show h ++ [.up (.record hd.u), .above (.refusal (.Neither (.Upward (.Transport pr dg))))] =
                    (h ++ [.up (.record hd.u)]) ++ [.above (.refusal (.Neither (.Upward (.Transport pr dg))))] by simp]
              exact ipEvolved_kept_snoc hrunInit2 hkept_up rfl
                (by simp [ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps, evH, tookAbove,
                    RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev, hw_dg, hcast_dg]) .nil .nil
            have hAt2 : r.At (r.clock l now) [.normal ev_comp, evH] := by
              intro y hy ty hty; simp at hy; rcases hy with rfl | rfl
              · exact hAt_comp _ (List.mem_singleton.mpr rfl) ty hty
              · change some (r.clock l now) = some ty at hty; injection hty with hty; exact hty.symm
            have hnow2 : sRel2.host.now.val = r.latest (l ++ [.normal ev_comp, evH]) := by
              rw [show l ++ [.normal ev_comp, evH] = (l ++ [.normal ev_comp]) ++ [evH] by simp,
                  IpLayerTop.latest_append, ev_latest_some _ (r.clock l now) rfl, ← hnow_comp, hsRel_host, hnow_eq_clk, hclk_eq, Nat.max_self]
            obtain ⟨es', st'', atSt', hAt', hOn'⟩ := ipEvolved_close (s' := sRel2) (st' := { st with q := { qRel with owed := qRel.owed ++ owe2 } })
              hrun0 hsound0 hcfgBase haddrs4 hroutes4 hroutes6
              hrun2 hinv_rel2 hinv6_rel hkept2 hnow2 hAt2 (Or.inr hnow_eq_clk)
            exact ⟨some .Protocol, ip_held_refused_proto s pr dg, sRel2, es', hrel_p,
              by rw [hu] at atSt'; exact ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩
      · obtain ⟨hw_dg, hcast_dg⟩ := hd.transportEq pr dg hu_eq
        obtain ⟨sRel2, owe2, hrel_p, hinv_rel20, _, _, hrf_step⟩ := v4_held_evolved_release (plain4 := plain4) hd now (some (some .Port))
        have hinv_rel2 : IpEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 sRel2 { qRel with owed := qRel.owed ++ owe2 } := by
          simpa [qRel, hflt] using hinv_rel20
        obtain ⟨hnow_rel2, hstep2⟩ := hrf_step .Port rfl
        have hnow_eq_clk : sRel2.host.now.val = r.clock l now := by rw [hnow_rel2, hclk_eq]; omega
        let evH : IpEvolvedEv := .normal (.handBack4 (r.clock l now) (wire hd.unit.val) (castOf hd.cast) .noPort owe2)
        have hrun2a : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
            ((l ++ [.normal ev_comp]) ++ [evH]) { st with q := { qRel with owed := qRel.owed ++ owe2 } } :=
          .snoc hrun_comp (IpEvolvedStep.normal id _ (by intro hr; cases hr) (by
            change Whole.Step (st.hostConfig c₀) ipChoices qRel _ _
            rw [hhc, ← hnow_eq_clk]; simpa [qRel, hflt] using hstep2))
        have hrun2 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
            (l ++ [.normal ev_comp, evH]) { st with q := { qRel with owed := qRel.owed ++ owe2 } } := by
          simpa [List.append_assoc] using hrun2a
        have hrunInit2 : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ ((l ++ [.normal ev_comp]) ++ [evH])
            { st with q := { qRel with owed := qRel.owed ++ owe2 } } :=
          runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun2a
        have hkept2 : Kept r RfcFormIpReading.ipReading (l ++ [.normal ev_comp, evH])
            (h ++ [.up (.record hd.u), .above (.refusal (.Refused ⟨dg⟩))]) := by
          rw [show l ++ [.normal ev_comp, evH] = (l ++ [.normal ev_comp]) ++ [evH] by simp,
              show h ++ [.up (.record hd.u), .above (.refusal (.Refused ⟨dg⟩))] =
                (h ++ [.up (.record hd.u)]) ++ [.above (.refusal (.Refused ⟨dg⟩))] by simp]
          exact ipEvolved_kept_snoc hrunInit2 hkept_up rfl
            (by simp [ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps, evH, tookAbove,
                RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev, hw_dg, hcast_dg]) .nil .nil
        have hAt2 : r.At (r.clock l now) [.normal ev_comp, evH] := by
          intro y hy ty hty; simp at hy; rcases hy with rfl | rfl
          · exact hAt_comp _ (List.mem_singleton.mpr rfl) ty hty
          · change some (r.clock l now) = some ty at hty; injection hty with hty; exact hty.symm
        have hnow2 : sRel2.host.now.val = r.latest (l ++ [.normal ev_comp, evH]) := by
          rw [show l ++ [.normal ev_comp, evH] = (l ++ [.normal ev_comp]) ++ [evH] by simp,
              IpLayerTop.latest_append, ev_latest_some _ (r.clock l now) rfl, ← hnow_comp, hsRel_host, hnow_eq_clk, hclk_eq, Nat.max_self]
        obtain ⟨es', st'', atSt', hAt', hOn'⟩ := ipEvolved_close (s' := sRel2) (st' := { st with q := { qRel with owed := qRel.owed ++ owe2 } })
          hrun0 hsound0 hcfgBase haddrs4 hroutes4 hroutes6
          hrun2 hinv_rel2 hinv6_rel hkept2 hnow2 hAt2 (Or.inr hnow_eq_clk)
        exact ⟨some .Port, ip_held_refused_port s dg, sRel2, es', hrel_p, ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩

/-- `Machines.Calls.HeldThen` for a completed IPv6 reassembly (`V6HeldEvolved`)
directly on `IpEvolvedRel` against `ipEvolvedRfc` (unconditional across any `r4`/`r6`). -/
theorem ipEvolvedRel_heldThen_v6
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64)
    (hcfgBase : c = { st.settings c₀ with gateway4 := st.gateway4, gateway6 := c.gateway6 })
    (haddrs4 : st.addrs4 = e4) (hroutes4 : st.routes4 = r4) (hroutes6 : st.routes6 = r6)
    (hruns : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) l st)
    (hkept : Kept (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)
    (hnow_eq : s.host.now.val = (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest l)
    (hnow_ge : min now.val (U64.max - 1) ≤ s.host.now.val)
    (hd : V6HeldEvolved c e4 e6 r4 r6 st.groups4 st.groups6 s st.q)
    (places : IpPlaces six₀ s := by ip_places) :
    Machines.Calls.HeldThen (IpTakesEvolved R MB) (ipEvolvedRfc c₀ e4₀ g4 g6 six₀)
      RfcFormIpReading.ipBackUp (IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor) s l h now := by
  let mem := StackEffect.Tx.ipMem R MB
  set r := ipEvolvedRfc c₀ e4₀ g4 g6 six₀
  have hrun0 : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ l st :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hruns
  have hclk_eq : r.clock l now = s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, ← hnow_eq]; omega
  obtain ⟨r', hrel_post⟩ := reasm_release_spec mem hd.rCfg s.reasm
    (st.q.reasm.filter (fun e => decide (e.1 ≠ hd.k))) hd.idx hd.k hd.heldInv
  let qRel : Whole.State := { st.q with reasm := st.q.reasm.filter (fun e => decide (e.1 ≠ hd.k)), held := none }
  have hinv_rel : IpEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 { s with reasm := r' } qRel :=
    hd.inv_on_free r' hrel_post.inv hrel_post.count_eq hrel_post.data_max_eq hrel_post.holding_count
  have hhc : st.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts; rw [haddrs4]; exact hostsOfConfig_now hcfgBase hinv_rel.six (hinv_rel.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 hcfgBase))) hinv_rel.loopback hinv_rel.timeout4
  have hsound0 : ∀ k0 r0, (k0, r0) ∈ st.q.reasm → (¬ ∃ n z, Finished r0 n z) → IpLayerRuns.Sound r0 := by
    intro k0 r0 hm hunf
    by_cases hkeq : k0 = hd.k
    · subst hkeq
      have hreq := pairwise_unique_val (ipEvolvedRuns_specInv hrun0).1 hm hd.memQ
      subst hreq; exact False.elim (hunf ⟨hd.n, hd.z, hd.finished⟩)
    · exact hinv_rel.sound k0 r0 (List.mem_filter.mpr ⟨hm, decide_eq_true hkeq⟩)
  obtain ⟨ss, _, hsl⟩ := hd.heldInv.wf.memSlices
  obtain ⟨hvl, hv6_sl, hcast_sl⟩ := hd.slotV6 ss hsl.slots_ref
  obtain ⟨hvl_s, hslot_ok⟩ := reasm_slot_spec mem s.reasm hd.idx hd.heldInv.wf hd.idxLt ss hsl.slots_ref
  have hlt : hd.idx < s.reasm.count := hd.idxLt
  have hunit' : reasm.Reassembly.unit mem s.reasm hd.idx = ok hd.unit := hd.unitOk
  have hheld_ok : (IpTakesEvolved R MB).held s = ok (some hd.u) := by
    have hge_f : ¬ (hd.idx ≥ s.reasm.count) := Nat.not_le.mpr hd.idxLt
    obtain ⟨sl, hsl_ok, hsl_eq⟩ := ok_of_spec (Slice.index_usize_spec ss hd.idx (by simpa [Slice.length] using hvl))
    change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held mem s = _
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held
    rw [hd.holdingEq]; simp only [hge_f, ↓reduceIte, hunit', bind_ok]
    rw [hsl.slots_ref, bind_ok, hsl_ok, bind_ok, bind_ok, hsl_eq, hv6_sl, hcast_sl]; exact hd.heldOk
  have hrel_none : (IpTakesEvolved R MB).HoldsInst.release s now none = ok { s with reasm := r' } := by
    change Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now none = _
    unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
    rw [hd.holdingEq]; simp only [hlt, ↓reduceIte, hslot_ok, bind_ok, hunit', hrel_post.ok_eq]
  have hrel_sn : (IpTakesEvolved R MB).HoldsInst.release s now (some none) = ok { s with reasm := r' } := by
    change Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now (some none) = _
    unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
    rw [hd.holdingEq]; simp only [hlt, ↓reduceIte, hslot_ok, bind_ok, hunit', hrel_post.ok_eq]
  obtain ⟨ev_comp, u', hstep_comp, hcomp_bel, hcomp_abv, hcomp_up, hcomp_dwn, hcomp_tm, hru_comp, htr6_opt⟩ :
      ∃ ev_comp u',
        Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q ev_comp qRel ∧
        ipEvolvedBelow c₀ (.normal ev_comp) = [] ∧ ipEvolvedAbove c₀ (.normal ev_comp) = [] ∧
        ipEvolvedUp c₀ (.normal ev_comp) = [u'] ∧ ipEvolvedDown c₀ (.normal ev_comp) = [] ∧
        (ipEvolvedTime c₀ (.normal ev_comp) = none ∨ ipEvolvedTime c₀ (.normal ev_comp) = some s.host.now.val) ∧
        ReadUp6 hd.u u' ∧
        (∀ pr' dg', hd.u = .Upward (.Transport pr' dg') →
          wire dg'.packet.val = wire hd.unit.val ∧ dg'.link = hd.cast ∧
          (∃ pr0 pos0, Accepted6 (hostOf c e4 e6 st.groups4 st.groups6) (wire hd.unit.val) pr0 pos0) ∧
          limit6 (wire hd.unit.val) ≤ U32.max) := by
    rcases hd.outcome with ⟨pr, rec6, hrecv, hno58, hru, htr_eq⟩ | ⟨pos, out, pr, x, hacc58, hrecv, hru, hans, _⟩
    · refine ⟨.completeReasm6 hd.k (wire hd.unit.val) (castOf hd.cast != .unicast) (.transport pr rec6),
        .upward (.transport pr rec6),
        ⟨hd.r, hd.n, hd.z, hd.body, hd.code, hd.memQ, hd.kV6, hd.notAbandoned, hd.notTooLong,
          hd.finished, hd.reasmBody, hd.reasmEcn, hd.fullEq, hd.linkEq, hrecv, hno58, by simp [qRel, hd.heldEq]⟩,
        rfl, rfl, rfl, rfl, Or.inl rfl, hru, fun pr' dg' hu_eq => ?_⟩
      obtain ⟨hw, hc, hlim⟩ := htr_eq pr' dg' hu_eq
      obtain ⟨pos0, hacc0, _⟩ := hrecv
      exact ⟨hw, hc, ⟨pr, pos0, hacc0⟩, hlim⟩
    · have hout_ne : out ≠ .none := fun h0 => by
        rw [h0] at hru; cases hu : hd.u with | ProbeDue _ _ => rw [hu] at hru; exact hru | Upward up => rw [hu] at hru; cases up <;> exact hru
      have hup_eq : ipEvolvedUp c₀ (.normal (.completeReasmIcmp6 s.host.now.val hd.k (wire hd.unit.val)
          (castOf hd.cast != .unicast) out (.toUpperLayer pr x) [])) = [.upward out] := by
        cases out with | none => exact absurd rfl hout_ne | transport _ _ | error _ _ => rfl
      refine ⟨.completeReasmIcmp6 s.host.now.val hd.k (wire hd.unit.val) (castOf hd.cast != .unicast) out (.toUpperLayer pr x) [],
        .upward out,
        ⟨hd.r, hd.n, hd.z, hd.body, hd.code, hd.memQ, hd.kV6, hd.notAbandoned, hd.notTooLong,
          hd.finished, hd.reasmBody, hd.reasmEcn, hd.fullEq, hd.linkEq, hrecv, pos,
          st.q.paths, st.q.sent6Frag, hacc58, hans st.q s.host.now.val st.q.paths st.q.sent6 st.q.sent6Frag,
          by simp [qRel, hd.heldEq]⟩,
        rfl, rfl, hup_eq, rfl, Or.inr rfl, hru, fun pr' dg' hu_eq => by
          exfalso; rw [hu_eq] at hru; cases out with | none => exact hru | error _ _ => exact hru | transport _ _ => cases hrecv⟩
  have hstep_drop : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q (.releaseHeld s.host.now.val hd.k) qRel :=
    ⟨hd.heldEq, hd.r, hd.n, hd.z, st.q.paths, st.q.pmtu4, hd.memQ, hd.finished,
      by simp [RfcFormIpReading.ipHostChoices], by simp [RfcFormIpReading.ipHostChoices], by simp [qRel]⟩
  have hrun_comp : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
      (l ++ [.normal ev_comp]) { st with q := qRel } :=
    .snoc hruns (IpEvolvedStep.normal (Whole.not_setsHost_of_above_nil hcomp_abv) qRel (Whole.not_reconfig_of_below_nil (H := hostsOfConfig c₀ c₀.gateway4 [] [] [] ⟨[], [], none, none⟩) (ch := ipChoices) hcomp_bel hcomp_abv)
      (by change Whole.Step (st.hostConfig c₀) ipChoices st.q ev_comp qRel; rw [hhc]; exact hstep_comp))
  have hrunInit_comp : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.normal ev_comp]) { st with q := qRel } :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun_comp
  have hnow_comp : s.host.now.val = r.latest (l ++ [.normal ev_comp]) := by
    rw [IpLayerTop.latest_append, ← hnow_eq]
    rcases hcomp_tm with htn | hts
    · rw [ev_latest_none _ htn]; simp
    · rw [ev_latest_some _ _ hts, Nat.max_self]
  constructor
  · -- Dropped (`release s now none`)
    let evD : IpEvolvedEv := .normal (.releaseHeld s.host.now.val hd.k)
    have hrunD : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ [evD]) { st with q := qRel } :=
      .snoc hruns (IpEvolvedStep.normal id qRel (by intro hr; cases hr)
        (by change Whole.Step (st.hostConfig c₀) ipChoices st.q _ qRel; rw [hhc]; exact hstep_drop))
    have hrunInitD : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [evD]) { st with q := qRel } :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrunD
    have hkeptD := ipEvolved_kept_snoc (xs := [.released]) hrunInitD hkept rfl rfl .nil .nil
    have hAtD : r.At (r.clock l now) [evD] := by
      intro x hx tx htx; simp at hx; subst hx; change some s.host.now.val = some tx at htx; injection htx with htx; omega
    have hnowD : s.host.now.val = r.latest (l ++ [evD]) := by
      rw [IpLayerTop.latest_append, ev_latest_some _ s.host.now.val rfl, ← hnow_eq, Nat.max_self]
    obtain ⟨es', st'', atSt', hAt', hOn'⟩ := ipEvolved_close (s' := { s with reasm := r' }) (st' := { st with q := qRel })
      hrun0 hsound0 hcfgBase haddrs4 hroutes4 hroutes6
      hrunD hinv_rel hd.reasm6Inv hkeptD hnowD hAtD (Or.inr hclk_eq.symm)
    exact ⟨{ s with reasm := r' }, es', hrel_none, ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩
  · refine ⟨some hd.u, hheld_ok, fun x hx => ?_⟩
    injection hx with hx; subst hx
    have hkept_up := ipEvolved_kept_snoc (xs := [.up (.record hd.u)]) hrunInit_comp hkept
      (by rw [hcomp_bel]; rfl) (by rw [hcomp_abv]; rfl)
      (by rw [hcomp_up]; exact .cons (readUp6_to_reading hd.u u' hru_comp) .nil)
      (by rw [hcomp_dwn]; exact .nil)
    have hAt_comp : r.At (r.clock l now) [.normal ev_comp] := by
      intro y hy ty hty; simp at hy; subst hy
      change ipEvolvedTime c₀ (.normal ev_comp) = some ty at hty
      rcases hcomp_tm with htn | hts
      · rw [htn] at hty; cases hty
      · rw [hts] at hty; injection hty with hty; omega
    constructor
    · obtain ⟨es', st'', atSt', hAt', hOn'⟩ := ipEvolved_close (s' := { s with reasm := r' }) (st' := { st with q := qRel })
        hrun0 hsound0 hcfgBase haddrs4 hroutes4 hroutes6
        hrun_comp hinv_rel hd.reasm6Inv hkept_up hnow_comp hAt_comp (Or.inr hclk_eq.symm)
      exact ⟨{ s with reasm := r' }, es', hrel_none, ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩
    · intro why hbu
      have href_trans : ∀ (pr : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8)) (which : Refused)
          (why' : fictionet_core.layer.PairRefusal
            (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
              (fictionet_interface_datagrams.Errored (Slice U8)))
            (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8)))),
          hd.u = .Upward (.Transport pr dg) →
          tookAbove RfcFormIpReading.ipReading (h ++ [.up (.record hd.u)]) [.above (.refusal why')] =
            [.handBack (wire dg.packet.val) (castOf dg.link) (match which with | .Protocol => .noTransport | .Port => .noPort)] →
          ∃ s'' es', (IpTakesEvolved R MB).HoldsInst.release s now (some (some which)) = ok s'' ∧
            IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s'' (l ++ es') (h ++ [.up (.record hd.u), .above (.refusal why')]) ∧
            r.At (r.clock l now) es' ∧ Machines.Calls.OnTime r l es' (r.clock l now) (r.clock l now) := by
        intro pr dg which why' hu_eq habv_eq
        obtain ⟨hw_dg, hcast_dg, hacc0, hlim32⟩ := htr6_opt pr dg hu_eq
        obtain ⟨eff, h_tick, htp⟩ := host_tick_val mem s.host now
        have heff_val : eff.val = s.host.now.val := by rw [htp.eff_val]; omega
        have hht := htp.host_eq; subst hht
        have hinv_t := hinv_rel.with_now (now' := eff) (by change s.host.now.val ≤ eff.val; omega)
          (by rw [heff_val]; exact hinv_rel.nowBelowMax)
        obtain ⟨h2, owe, sg6, q2, href⟩ := v6_refused_evolved { s with host := { s.host with now := eff }, reasm := r' } qRel eff
          hd.cast hd.unit which hinv_t rfl hacc0 hlim32
        have hrun_rel : (IpTakesEvolved R MB).HoldsInst.release s now (some (some which)) = ok { s with host := h2, reasm := r' } := by
          have hrr : v6.refused mem { s.host with now := eff } eff hd.cast hd.unit which = ok h2 := href.refused_ok
          change Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now (some (some which)) = _
          unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
          rw [hd.holdingEq]; simp only [hlt, ↓reduceIte, hslot_ok, bind_ok, hunit']
          rw [hv6_sl, hcast_sl, htp.run, bind_ok]
          change (do let h' ← v6.refused mem { s.host with now := eff } eff hd.cast hd.unit which
                     let rx ← reasm.Reassembly.release mem s.reasm
                     ok { s with host := h', reasm := rx }) = _
          rw [hrr, bind_tc_ok, hrel_post.ok_eq, bind_tc_ok]
        let wEv : Whole.Ev := .handBack6 (r.clock l now) (wire hd.unit.val) (castOf hd.cast)
          (match (generalizing := false) which with | .Protocol => .noTransport | .Port => .noPort) owe
        let evH : IpEvolvedEv := .routed wEv (r.clock l now) none sg6
        have hstep_ev : IpEvolvedStep c₀ { st with q := qRel } evH { st with q := q2 } := by
          refine ⟨by simp [wEv, Whole.Ev.SetsHost], by simp [wEv, Whole.Ev.Reconfig], Or.inr rfl, (fun _ h => by cases h), ?_, q2, ?_, rfl⟩
          · intro gw hgw; rw [hclk_eq, ← heff_val, hroutes6]; exact href.route_ok gw hgw
          · have hhc' : ({ st with q := qRel } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := hhc
            dsimp only [wEv]; rw [hhc', hclk_eq, ← heff_val]; cases which <;> exact href.step
        have hrun2a : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
            ((l ++ [.normal ev_comp]) ++ [evH]) { st with q := q2 } := .snoc hrun_comp hstep_ev
        have hrun2 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
            (l ++ [.normal ev_comp, evH]) { st with q := q2 } := by simpa [List.append_assoc] using hrun2a
        have hrunInit2 : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ ((l ++ [.normal ev_comp]) ++ [evH]) { st with q := q2 } :=
          runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun2a
        have hkept2 : Kept r RfcFormIpReading.ipReading (l ++ [.normal ev_comp, evH])
            (h ++ [.up (.record hd.u), .above (.refusal why')]) := by
          rw [show l ++ [.normal ev_comp, evH] = (l ++ [.normal ev_comp]) ++ [evH] by simp,
              show h ++ [.up (.record hd.u), .above (.refusal why')] = (h ++ [.up (.record hd.u)]) ++ [.above (.refusal why')] by simp]
          exact ipEvolved_kept_snoc hrunInit2 hkept_up rfl
            (by rw [habv_eq, hw_dg, hcast_dg]; simp [ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps, evH, wEv]) .nil .nil
        have hAt2 : r.At (r.clock l now) [.normal ev_comp, evH] := by
          intro y hy ty hty; simp at hy; rcases hy with rfl | rfl
          · exact hAt_comp _ (List.mem_singleton.mpr rfl) ty hty
          · change some (r.clock l now) = some ty at hty; injection hty with hty; exact hty.symm
        have hnow2 : h2.now.val = r.latest (l ++ [.normal ev_comp, evH]) := by
          rw [show l ++ [.normal ev_comp, evH] = (l ++ [.normal ev_comp]) ++ [evH] by simp,
              IpLayerTop.latest_append, ev_latest_some _ (r.clock l now) rfl, ← hnow_comp, href.core.now_eq, heff_val, hclk_eq, Nat.max_self]
        obtain ⟨es', st'', atSt', hAt', hOn'⟩ := ipEvolved_close (s' := { s with host := h2, reasm := r' }) (st' := { st with q := q2 })
          hrun0 hsound0 hcfgBase haddrs4 hroutes4 hroutes6
          hrun2 href.inv (by change ReasmV6Inv _ q2.reasm; rw [href.reasm_eq]; exact hd.reasm6Inv) hkept2 hnow2 hAt2
          (Or.inr (by change h2.now.val = r.clock l now; rw [href.core.now_eq, heff_val, hclk_eq]))
        exact ⟨{ s with host := h2, reasm := r' }, es', hrun_rel, ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩
      rcases hbu with rfl | ⟨pr, dg, hu_eq, rfl⟩
      · cases hu : hd.u with
        | ProbeDue _ _ =>
          exfalso; rcases hd.outcome with ⟨_, _, _, _, hru, _⟩ | ⟨_, _, _, _, _, _, hru, _, _⟩ <;> rw [hu] at hru <;> exact hru
        | Upward up =>
          cases up with
          | Error pr e =>
            let evE : IpEvolvedEv := .normal (.errorBack pr.val (RfcFormIpReading.ipErrorOf e))
            have hrun2a : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
                ((l ++ [.normal ev_comp]) ++ [evE]) { st with q := qRel } :=
              .snoc hrun_comp (IpEvolvedStep.normal id qRel (by intro hr; cases hr) rfl)
            have hrun2 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
                (l ++ [.normal ev_comp, evE]) { st with q := qRel } := by simpa [List.append_assoc] using hrun2a
            have hrunInit2 : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ ((l ++ [.normal ev_comp]) ++ [evE]) { st with q := qRel } :=
              runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun2a
            have hkept2 : Kept r RfcFormIpReading.ipReading (l ++ [.normal ev_comp, evE])
                (h ++ [.up (.record hd.u), .above (.refusal (.Neither (.Upward (.Error pr e))))]) := by
              rw [show l ++ [.normal ev_comp, evE] = (l ++ [.normal ev_comp]) ++ [evE] by simp,
                  show h ++ [.up (.record hd.u), .above (.refusal (.Neither (.Upward (.Error pr e))))] =
                    (h ++ [.up (.record hd.u)]) ++ [.above (.refusal (.Neither (.Upward (.Error pr e))))] by simp]
              exact ipEvolved_kept_snoc hrunInit2 hkept_up rfl
                (by simp [ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps, evE, tookAbove, RfcFormIpReading.ipReading])
                .nil .nil
            have hAt2 : r.At (r.clock l now) [.normal ev_comp, evE] := by
              intro y hy ty hty; simp at hy; rcases hy with rfl | rfl
              · exact hAt_comp _ (List.mem_singleton.mpr rfl) ty hty
              · cases hty
            have hnow2 : s.host.now.val = r.latest (l ++ [.normal ev_comp, evE]) := by
              rw [show l ++ [.normal ev_comp, evE] = (l ++ [.normal ev_comp]) ++ [evE] by simp,
                  IpLayerTop.latest_append, ev_latest_none _ rfl, Nat.max_zero, ← hnow_comp]
            obtain ⟨es', st'', atSt', hAt', hOn'⟩ := ipEvolved_close (s' := { s with reasm := r' }) (st' := { st with q := qRel })
              hrun0 hsound0 hcfgBase haddrs4 hroutes4 hroutes6
              hrun2 hinv_rel hd.reasm6Inv hkept2 hnow2 hAt2 (Or.inr hclk_eq.symm)
            exact ⟨none, ip_held_refused_error s pr e, { s with reasm := r' }, es', hrel_sn,
              by rw [hu] at atSt'; exact ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩
          | Transport pr dg =>
            obtain ⟨s'', es', hrel_p, hrel', hAt', hOn'⟩ := href_trans pr dg .Protocol (.Neither (.Upward (.Transport pr dg))) hu
              (by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
            exact ⟨some .Protocol, ip_held_refused_proto s pr dg, s'', es', hrel_p,
              by rw [hu] at hrel'; exact hrel', hAt', hOn'⟩
      · obtain ⟨s'', es', hrel_p, hrel', hAt', hOn'⟩ := href_trans pr dg .Port (.Refused ⟨dg⟩) hu_eq
          (by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
        exact ⟨some .Port, ip_held_refused_port s dg, s'', es', hrel_p, hrel', hAt', hOn'⟩

theorem ev_latest_some_v6
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    (ev : IpEvolvedEv) (t : Nat) (h : ipEvolvedTime c₀ ev = some t) :
    (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest [ev] = t := by
  simp [Machines.Rfc.latest, ipEvolvedRfc, Machines.Rfc.ofSteps, h]

theorem runs_init_of_ctor6
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop} {l : List IpEvolvedEv} {st : IpEvolvedState}
    (h : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) l st) :
    IpEvolvedRuns c₀ e4₀ g4 g6 six₀ l st :=
  runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) h

/-- Generalization of `ipEvolved_close` that also synchronizes `r.latest` when
`Host.set_now` advanced `s'.host.now` to `t` ahead of `r.latest (l ++ es)` by
appending one silent `.normal (.age t k4 k6)` event. -/
theorem ipEvolved_close_le
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s' : StackDriven.IpState R MB} {l es : List IpEvolvedEv} {h xs : List IpEv}
    {st0 st' : IpEvolvedState} {t : Nat}
    (hrun0 : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ l st0)
    (hsound0 : ∀ k r, (k, r) ∈ st0.q.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (hcfgBase : c = { st'.settings c₀ with gateway4 := st'.gateway4, gateway6 := c.gateway6 })
    (haddrs4 : st'.addrs4 = e4) (hroutes4 : st'.routes4 = r4) (hroutes6 : st'.routes6 = r6)
    (hruns' : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ es) st')
    (hinv' : IpEvolvedInv c e4 e6 r4 r6 st'.groups4 st'.groups6 s' st'.q)
    (hinv6' : ReasmV6Inv (hostOf c e4 e6 st'.groups4 st'.groups6) st'.q.reasm)
    (hkept' : Kept (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ es) (h ++ xs))
    (hnow_le : (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es) ≤ s'.host.now.val)
    (hAt : (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).At t es)
    (hsync : (st'.q.aged = s'.host.now.val ∧ s'.host.now.val = (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es)) ∨
      s'.host.now.val = t)
    (places : IpPlaces six₀ s' := by ip_places) :
    ∃ es' st'',
      IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es') (h ++ xs) st'' ∧
      (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).At t es' ∧
      Machines.Calls.OnTime (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) l es' t t ∧
      st''.groups4 = st'.groups4 ∧ st''.groups6 = st'.groups6 := by
  have hMtu : c.mtu = c₀.mtu := by rw [hcfgBase]
  rcases hsync with ⟨haged, hnow_eq⟩ | hnow_t
  · exact ⟨es, st', {
      cfgBase := hcfgBase, addrs4Eq := haddrs4, routes4Eq := hroutes4, routes6Eq := hroutes6, places := places
      runs := hruns', inv := hinv', v6_entries := hinv6', kept := hkept', now_eq := hnow_eq, aged := haged },
      hAt, ipEvolved_onTime_of_runs hrun0 hsound0 (runs_init_of_ctor6 hruns') hinv'.heldNone
        (fun f hf => by rw [← hMtu]; exact hinv'.owedWire f hf) hAt, rfl, rfl⟩
  · obtain ⟨k4, k6, qa, hStep, hInvQa, hShape⟩ := hinv'.age_step s'.host.now.val hinv'.agedLe (le_refl _)
    have hhc : st'.hostConfig c₀ = hostOf c e4 e6 st'.groups4 st'.groups6 := by
      unfold IpEvolvedState.hostConfig IpEvolvedState.hosts; rw [haddrs4]; exact hostsOfConfig_now hcfgBase hinv'.six (hinv'.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 hcfgBase))) hinv'.loopback hinv'.timeout4
    let evA : IpEvolvedEv := .normal (.age s'.host.now.val k4 k6)
    have hrunsA : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
        (l ++ (es ++ [evA])) { st' with q := qa } := by
      rw [← List.append_assoc]
      exact .snoc hruns' (IpEvolvedStep.normal id qa (by intro hr; cases hr) (by
        change Whole.Step (st'.hostConfig c₀) ipChoices st'.q (.age s'.host.now.val k4 k6) qa
        rw [hhc]; exact hStep))
    have hrunInitA := runs_init_of_ctor6 hrunsA
    have hAtA : (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).At t (es ++ [evA]) := by
      intro x hx tx htx; simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl; exact hAt x hx tx htx
      change some s'.host.now.val = some tx at htx; injection htx with htx; omega
    have hkeptA : Kept (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ (es ++ [evA])) (h ++ xs) := by
      rw [← List.append_assoc] at hrunInitA ⊢
      exact ⟨⟨_, hrunInitA⟩,
        by simpa [ipEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, ipEvolvedBelow, evA, Whole.whole] using hkept'.below,
        by simpa [ipEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, ipEvolvedAbove, evA, Whole.whole] using hkept'.above,
        by simpa [Machines.Rfc.madeUp, ipEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, ipEvolvedUp, evA, Whole.whole] using hkept'.up,
        by simpa [Machines.Rfc.madeDown, ipEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, ipEvolvedDown, evA, Whole.whole] using hkept'.down⟩
    have hnowA : s'.host.now.val = (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ (es ++ [evA])) := by
      rw [← List.append_assoc, IpLayerTop.latest_append, ev_latest_some_v6 _ s'.host.now.val rfl]; omega
    exact ⟨es ++ [evA], { st' with q := qa }, {
      cfgBase := hcfgBase, addrs4Eq := haddrs4, routes4Eq := hroutes4, routes6Eq := hroutes6, places := places
      runs := hrunsA, inv := hInvQa, v6_entries := by rw [hShape]; exact hinv6'
      kept := hkeptA, now_eq := hnowA, aged := by rw [hShape] },
      hAtA, ipEvolved_onTime_of_runs hrun0 hsound0 hrunInitA hInvQa.heldNone
        (fun f hf => by rw [← hMtu]; exact hInvQa.owedWire f hf) hAtA, rfl, rfl⟩

end EvolvedHeld

#print axioms ipEvolvedRel_heldThen_v4
#print axioms ipEvolvedRel_heldThen_v6
#print axioms ipEvolved_close_le

end StackGlue.Poll
