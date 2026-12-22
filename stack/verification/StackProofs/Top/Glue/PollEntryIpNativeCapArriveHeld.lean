import StackProofs.Top.Glue.PollEntryIpNativeCapArriveRefuse
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedHeld

/-!
`HeldThen` specifications for completed IPv4 and IPv6 reassemblies on
`IpNativeCapEvolvedRel` for `576 ≤ c₀.mtu.val`.
-/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section CapArriveHeld

variable {R MB : Usize}

private theorem cap_ev_latest_none {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    (ev : IpEvolvedEv) (h : ipEvolvedTime c₀ ev = none) : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest [ev] = 0 := by
  simp [Machines.Rfc.latest, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, h]

private theorem cap_ev_latest_some {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    (ev : IpEvolvedEv) (t : Nat) (h : ipEvolvedTime c₀ ev = some t) : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest [ev] = t := by
  simp [Machines.Rfc.latest, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, h]

private theorem cap_held_refused_err (s : StackDriven.IpState R MB) pr e : (ipTakes R MB).held_refused s (.Neither (.Upward (.Error pr e))) = ok none := by
  change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused (ipMem R MB) s _ = _; simp [Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused, refusal_of]
private theorem cap_held_refused_proto (s : StackDriven.IpState R MB) pr dg : (ipTakes R MB).held_refused s (.Neither (.Upward (.Transport pr dg))) = ok (some .Protocol) := by
  change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused (ipMem R MB) s _ = _; simp [Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused, refusal_of]
private theorem cap_held_refused_port (s : StackDriven.IpState R MB) dg : (ipTakes R MB).held_refused s (.Refused ⟨dg⟩) = ok (some .Port) := by
  change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused (ipMem R MB) s _ = _; simp [Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused, refusal_of]

private theorem cap_pairwise_unique_val {α β : Type} {xs : List (α × β)} {k : α} {v₁ v₂ : β}
    (hpw : xs.Pairwise (fun a b => a.1 ≠ b.1)) (h₁ : (k, v₁) ∈ xs) (h₂ : (k, v₂) ∈ xs) : v₁ = v₂ := by
  induction xs with
  | nil => cases h₁
  | cons p rest ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hhead, htail⟩
    rcases List.mem_cons.mp h₁ with h1 | h1 <;> rcases List.mem_cons.mp h₂ with h2 | h2
    · exact (Prod.mk.inj (h1.trans h2.symm)).2
    · exact False.elim (hhead _ h2 (by rw [← h1]))
    · exact False.elim (hhead _ h1 (by rw [← h2]))
    · exact ih htail h1 h2

/-- `Machines.Calls.HeldThen` for a completed IPv4 reassembly on
`IpNativeCapEvolvedRel` for `576 ≤ c₀.mtu.val`. -/
theorem ipNativeCapEvolvedRel_heldThen_v4
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (_h576 : 576 ≤ c₀.mtu.val)
    (hcfgBase : c = { st.settings c₀ with gateway4 := st.gateway4, gateway6 := c.gateway6 })
    (haddrs4 : st.addrs4 = e4) (hroutes4 : st.routes4 = r4) (hroutes6 : st.routes6 = r6)
    (hruns : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀) l st)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) st.q.reasm)
    (hkept : Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)
    (hnow_eq : s.host.now.val = (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest l)
    (hnow_ge : min now.val (U64.max - 1) ≤ s.host.now.val)
    (hSixLen : s.host.six.len.val ≤ 8)
    (hSixValid : ∀ e ∈ s.host.six.addresses.val.take s.host.six.len.val,
      e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1)
    (hSixCap : SixCapRel (stackV6Cap s) s.host.six e6 c.gateway6 st.q.six)
    (hd : V4HeldEvolved c e4 e6 r4 r6 st.groups4 st.groups6 (withShadowSix s e6) (withShadowQSix st.q s.host.six e6))
    (plain4 : c.any_ip = false ∨ r4 = [])
    (places : IpPlaces six₀ s := by ip_places) :
    Machines.Calls.HeldThen (ipTakes R MB) (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀)
      RfcFormIpReading.ipBackUp (IpNativeCapEvolvedRel c₀ e4₀ g4 g6 six₀ ctor) s l h now := by
  let mem := ipMem R MB
  set r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
  have hrun0 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ l st :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hruns
  have hclk_eq : r.clock l now = s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, ← hnow_eq]; omega
  let qRel : Whole.State := { st.q with reasm := st.q.reasm.filter (fun e => decide (e.1 ≠ hd.k)), held := none }
  have hflt : st.q.reasm.filter (fun e => !decide (e.1 = hd.k)) = st.q.reasm.filter (fun e => decide (e.1 ≠ hd.k)) := by
    congr 1
  obtain ⟨sRelSh, owe0, hrel_noneSh, hinv_rel0, _, hsame0, _⟩ := v4_held_evolved_release (plain4 := plain4) hd now none
  obtain ⟨hsRel_hostSh, howe0_nil⟩ := hsame0 (Or.inl rfl)
  obtain ⟨sRel, hrel_none, hSixRel, hLimRel, hShRel⟩ :=
    sixLim_transport_state (f := fun s0 => (ipTakes R MB).HoldsInst.release s0 now none)
      (fun s0 x lim => ip_release_sixLim mem s0 now none x lim) hrel_noneSh
  have hinv_relSh : IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 (withShadowSix sRel e6) (withShadowQSix qRel sRel.host.six e6) := by
    have h0 : IpEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 sRelSh (withShadowQSix qRel s.host.six e6) := by
      simpa [howe0_nil, hflt, qRel, withShadowQSix] using hinv_rel0
    simpa only [hShRel, hSixRel] using h0.toNative
  have hinv_relCap : IpNativeCapInv c e4 e6 r4 r6 st.groups4 st.groups6 sRel qRel :=
    { shadowInv := hinv_relSh
      sixLen := by rw [hSixRel]; exact hSixLen
      sixValid := by show ∀ e ∈ sRel.host.six.addresses.val.take sRel.host.six.len.val, _; rw [hSixRel]; exact hSixValid
      six := by
        show SixCapRel (stackV6Cap sRel) sRel.host.six e6 c.gateway6 st.q.six
        have hCapEq : stackV6Cap sRel = stackV6Cap s := by unfold stackV6Cap; rw [hLimRel]
        rw [hCapEq, hSixRel]; exact hSixCap }
  have hhc : st.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    have hSh := hostsOfConfig_now (e4 := e4) (g4 := st.groups4) (g6 := st.groups6) (six₀ := st.q.six)
      hcfgBase hinv_relSh.six (hinv_relSh.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 hcfgBase))) hinv_relSh.loopback hinv_relSh.timeout4
    have hHeld : st.q.six.held = (shadowQSixOf e6 sRel.host.six).held := hinv_relCap.six.held
    have hDef : st.q.six.defaultRouter = (shadowQSixOf e6 sRel.host.six).defaultRouter := by
      unfold Whole.Six.defaultRouter shadowQSixOf; rw [hinv_relCap.six.gateway, hinv_relCap.six.router]
    unfold Whole.Hosts.now at hSh; unfold IpEvolvedState.hostConfig IpEvolvedState.hosts Whole.Hosts.now
    rw [haddrs4, hHeld, hDef]; exact hSh
  have hsRel_now : sRel.host.now = s.host.now := by
    have h1 : (withShadowSix sRel e6).host.now = sRelSh.host.now := congrArg (fun u => u.host.now) hShRel
    change (withShadowSix sRel e6).host.now = _; rw [h1, hsRel_hostSh]; rfl
  have hinv6_rel : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) qRel.reasm :=
    fun k0 r0 hm hk0 => hinv6 k0 r0 (List.mem_filter.mp hm).1 hk0
  have hsound0 : ∀ k0 r0, (k0, r0) ∈ st.q.reasm → (¬ ∃ n z, Finished r0 n z) → IpLayerRuns.Sound r0 := by
    intro k0 r0 hm hunf
    by_cases hkeq : k0 = hd.k
    · subst hkeq
      have hreq := cap_pairwise_unique_val (ipNativeEvolvedRuns_specInv hrun0).1 hm hd.memQ
      subst hreq; exact False.elim (hunf ⟨hd.n, hd.z, hd.finished⟩)
    · exact hinv_relSh.sound k0 r0 (List.mem_filter.mpr ⟨hm, decide_eq_true hkeq⟩)
  obtain ⟨ev_comp, u', hstep_compSh, hcomp_bel, hcomp_abv, hcomp_up, hcomp_dwn, hcomp_tm, hru_comp⟩ :
      ∃ ev_comp u',
        Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices (withShadowQSix st.q s.host.six e6) ev_comp (withShadowQSix qRel s.host.six e6) ∧
        ipEvolvedBelow c₀ (.normal ev_comp) = [] ∧ ipEvolvedAbove c₀ (.normal ev_comp) = [] ∧
        ipEvolvedUp c₀ (.normal ev_comp) = [u'] ∧ ipEvolvedDown c₀ (.normal ev_comp) = [] ∧
        (ipEvolvedTime c₀ (.normal ev_comp) = none ∨ ipEvolvedTime c₀ (.normal ev_comp) = some s.host.now.val) ∧
        ReadUp4 hd.u u' := by
    have hHeldEq : st.q.held = some hd.k := hd.heldEq
    rcases hd.outcome with ⟨hpne, out, hrecv, pr, d, rfl, hru⟩ | ⟨hp1, hia, out, hri, ⟨pr, e, rfl, hru⟩, hans⟩
    · exact ⟨.completeReasm4 hd.k (wire hd.unit.val) (castOf hd.cast) (.transport pr d), .upward (.transport pr d),
        ⟨hd.r, hd.n, hd.z, hd.body, hd.code, hd.memQ, hd.kV4, hd.finished, hd.fitLimit, hd.reasmBody, hd.reasmEcn,
          hd.fullEq, hd.linkEq, hrecv, (fun h => hpne h.1), by simp [qRel, withShadowQSix, hHeldEq]⟩,
        rfl, rfl, rfl, rfl, Or.inl rfl, hru⟩
    · obtain ⟨act, ha⟩ := hans s.host.now.val st.q.paths
      exact ⟨.completeReasmIcmp4 s.host.now.val hd.k (wire hd.unit.val) (castOf hd.cast) (.error pr e) act [],
        .upward (.error pr e),
        ⟨hd.r, hd.n, hd.z, hd.body, hd.code, hd.memQ, hd.kV4, hd.finished, hd.fitLimit, hd.reasmBody, hd.reasmEcn,
          hd.fullEq, hd.linkEq, hp1, hia.1, hri, st.q.paths, st.q.owed, ha, IpLayerRedirect.rerouted_refl _ _ _,
          by simp [qRel, withShadowQSix, hHeldEq, RfcFormIpReading.ipHostChoices]⟩,
        rfl, rfl, rfl, rfl, Or.inr rfl, hru⟩
  obtain ⟨_, hstep_comp⟩ := wholeStep_lift_six hstep_compSh st.q.six
  have hstep_drop : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q
      (.releaseHeld s.host.now.val hd.k (some (wire hd.unit.val, castOf hd.cast))) qRel :=
    ⟨hd.heldEq, hd.r, hd.n, hd.z, st.q.paths, st.q.pmtu4, hd.memQ, hd.finished,
      by simp [RfcFormIpReading.ipHostChoices], by simp [RfcFormIpReading.ipHostChoices], by simp [qRel]⟩
  have hrun_comp : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
      (l ++ [.normal ev_comp]) { st with q := qRel } :=
    .snoc hruns (IpEvolvedStep.normal (Whole.not_setsHost_of_above_nil hcomp_abv) qRel (Whole.not_reconfig_of_below_nil (H := hostsOfConfig c₀ c₀.gateway4 [] [] [] ⟨[], [], none, none⟩) (ch := ipChoices) hcomp_bel hcomp_abv)
      (by change Whole.Step (st.hostConfig c₀) ipChoices st.q ev_comp qRel; rw [hhc]; exact hstep_comp))
  have hrunInit_comp : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.normal ev_comp]) { st with q := qRel } :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun_comp
  have hnow_comp : sRel.host.now.val = r.latest (l ++ [.normal ev_comp]) := by
    rw [hsRel_now, IpLayerTop.latest_append, ← hnow_eq]
    rcases hcomp_tm with htn | hts
    · rw [cap_ev_latest_none _ htn]; simp
    · rw [cap_ev_latest_some _ _ hts, Nat.max_self]
  constructor
  · let evD : IpEvolvedEv := .normal (.releaseHeld s.host.now.val hd.k (some (wire hd.unit.val, castOf hd.cast)))
    have hrunD : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀) (l ++ [evD]) { st with q := qRel } :=
      .snoc hruns (IpEvolvedStep.normal id qRel (by intro hr; cases hr)
        (by change Whole.Step (st.hostConfig c₀) ipChoices st.q _ qRel; rw [hhc]; exact hstep_drop))
    have hrunInitD : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [evD]) { st with q := qRel } :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrunD
    have hkeptD := ipNativeCap_kept_snoc (xs := [.released]) hrunInitD hkept rfl rfl .nil .nil
    have hAtD : r.At (r.clock l now) [evD] := by
      intro x hx tx htx; simp at hx; subst hx; change some s.host.now.val = some tx at htx; injection htx with htx; omega
    have hnowD : sRel.host.now.val = r.latest (l ++ [evD]) := by
      rw [hsRel_now, IpLayerTop.latest_append, cap_ev_latest_some _ s.host.now.val rfl, ← hnow_eq, Nat.max_self]
    obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeCap_close_le (s' := sRel) (st' := { st with q := qRel })
      hrun0 hsound0 hcfgBase haddrs4 hroutes4 hroutes6
      hrunD hinv_relCap hinv6_rel hkeptD (le_of_eq hnowD.symm) hAtD (Or.inr (by rw [hsRel_now, hclk_eq]))
    exact ⟨sRel, es', hrel_none, ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩
  · have hheldReal : (ipTakes R MB).held s = ok (some hd.u) :=
      sixLim_transport_read (f := fun s0 => (ipTakes R MB).held s0)
        (fun s0 x lim => ip_takes_held_sixLim mem s0 x lim) (v4_held_evolved_held hd)
    refine ⟨some hd.u, hheldReal, fun x hx => ?_⟩
    injection hx with hx; subst hx
    have hkept_up := ipNativeCap_kept_snoc (xs := [.up (.record hd.u)]) hrunInit_comp hkept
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
    · obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeCap_close_le (s' := sRel) (st' := { st with q := qRel })
        hrun0 hsound0 hcfgBase haddrs4 hroutes4 hroutes6
        hrun_comp hinv_relCap hinv6_rel hkept_up (le_of_eq hnow_comp.symm) hAt_comp (Or.inr (by rw [hsRel_now, hclk_eq]))
      exact ⟨sRel, es', hrel_none, ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩
    · intro why hbu
      have href4 : ∀ (pr : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8)) (which : Refused)
          (why' : fictionet_core.layer.PairRefusal
            (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
              (fictionet_interface_datagrams.Errored (Slice U8)))
            (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8)))),
          hd.u = .Upward (.Transport pr dg) →
          tookAbove RfcFormIpReading.ipReading (h ++ [.up (.record hd.u)]) [.above (.refusal why')] =
            [.handBack (wire dg.packet.val) (castOf dg.link) (match which with | .Protocol => .noTransport | .Port => .noPort)] →
          ∃ s'' es', (ipTakes R MB).HoldsInst.release s now (some (some which)) = ok s'' ∧
            IpNativeCapEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s'' (l ++ es') (h ++ [.up (.record hd.u), .above (.refusal why')]) ∧
            r.At (r.clock l now) es' ∧ Machines.Calls.OnTime r l es' (r.clock l now) (r.clock l now) := by
        intro pr dg which why' hu_eq habv_eq
        obtain ⟨hw_dg, hcast_dg⟩ := hd.transportEq pr dg hu_eq
        obtain ⟨sRel2Sh, owe2, hrel_pSh, hinv_rel20, _, _, hrf_step⟩ := v4_held_evolved_release (plain4 := plain4) hd now (some (some which))
        obtain ⟨sRel2, hrel_p, hSix2, hLim2, hSh2⟩ :=
          sixLim_transport_state (f := fun s0 => (ipTakes R MB).HoldsInst.release s0 now (some (some which)))
            (fun s0 x lim => ip_release_sixLim mem s0 now (some (some which)) x lim) hrel_pSh
        obtain ⟨hnow_rel2Sh, hstep2Sh⟩ := hrf_step which rfl
        have hnow_rel2_eq : sRel2Sh.host.now.val = r.clock l now := by
          have h1 : sRel2Sh.host.now.val = max (min now.val (U64.max - 1)) s.host.now.val := hnow_rel2Sh
          rw [h1, hclk_eq]; omega
        have hnow_eq_clk : sRel2.host.now.val = r.clock l now := by
          have h1 : (withShadowSix sRel2 e6).host.now = sRel2Sh.host.now := congrArg (fun u => u.host.now) hSh2
          change (withShadowSix sRel2 e6).host.now.val = _; rw [h1, hnow_rel2_eq]
        let q2 : Whole.State := { qRel with owed := qRel.owed ++ owe2 }
        have hinv_rel2Sh : IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 (withShadowSix sRel2 e6) (withShadowQSix q2 sRel2.host.six e6) := by
          have h0 : IpEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 sRel2Sh (withShadowQSix q2 s.host.six e6) := by
            simpa [q2, qRel, hflt, withShadowQSix] using hinv_rel20
          simpa only [hSh2, hSix2] using h0.toNative
        have hinv_rel2Cap : IpNativeCapInv c e4 e6 r4 r6 st.groups4 st.groups6 sRel2 q2 :=
          { shadowInv := hinv_rel2Sh
            sixLen := by rw [hSix2]; exact hSixLen
            sixValid := by show ∀ e ∈ sRel2.host.six.addresses.val.take sRel2.host.six.len.val, _; rw [hSix2]; exact hSixValid
            six := by
              show SixCapRel (stackV6Cap sRel2) sRel2.host.six e6 c.gateway6 st.q.six
              have hCapEq : stackV6Cap sRel2 = stackV6Cap s := by unfold stackV6Cap; rw [hLim2]
              rw [hCapEq, hSix2]; exact hSixCap }
        let wEv : Whole.Ev := .handBack4 (r.clock l now) (wire hd.unit.val) (castOf hd.cast)
          (match (generalizing := false) which with | .Protocol => .noTransport | .Port => .noPort) owe2
        have hstep2Sh' : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices
            (withShadowQSix qRel s.host.six e6) wEv (withShadowQSix q2 s.host.six e6) := by
          dsimp only [wEv]; rw [← hnow_rel2_eq]; cases which <;> simpa [q2, qRel, hflt, withShadowQSix] using hstep2Sh
        obtain ⟨_, hstep2⟩ := wholeStep_lift_six hstep2Sh' st.q.six
        let evH : IpEvolvedEv := .normal wEv
        have hrun2a : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
            ((l ++ [.normal ev_comp]) ++ [evH]) { st with q := q2 } :=
          .snoc hrun_comp (IpEvolvedStep.normal id q2 (by intro hr; cases hr) (by
            change Whole.Step (st.hostConfig c₀) ipChoices qRel _ _; rw [hhc]; exact hstep2))
        have hrun2 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
            (l ++ [.normal ev_comp, evH]) { st with q := q2 } := by simpa [List.append_assoc] using hrun2a
        have hrunInit2 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ ((l ++ [.normal ev_comp]) ++ [evH]) { st with q := q2 } :=
          runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun2a
        have hkept2 : Kept r RfcFormIpReading.ipReading (l ++ [.normal ev_comp, evH])
            (h ++ [.up (.record hd.u), .above (.refusal why')]) := by
          rw [show l ++ [.normal ev_comp, evH] = (l ++ [.normal ev_comp]) ++ [evH] by simp,
              show h ++ [.up (.record hd.u), .above (.refusal why')] =
                (h ++ [.up (.record hd.u)]) ++ [.above (.refusal why')] by simp]
          exact ipNativeCap_kept_snoc hrunInit2 hkept_up rfl
            (by rw [habv_eq, hw_dg, hcast_dg]; simp [ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps, evH, wEv]) .nil .nil
        have hAt2 : r.At (r.clock l now) [.normal ev_comp, evH] := by
          intro y hy ty hty; simp at hy; rcases hy with rfl | rfl
          · exact hAt_comp _ (List.mem_singleton.mpr rfl) ty hty
          · change some (r.clock l now) = some ty at hty; injection hty with hty; exact hty.symm
        have hnow2 : sRel2.host.now.val = r.latest (l ++ [.normal ev_comp, evH]) := by
          rw [show l ++ [.normal ev_comp, evH] = (l ++ [.normal ev_comp]) ++ [evH] by simp,
              IpLayerTop.latest_append, cap_ev_latest_some _ (r.clock l now) rfl, ← hnow_comp, hsRel_now, hnow_eq_clk, hclk_eq, Nat.max_self]
        obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeCap_close_le (s' := sRel2) (st' := { st with q := q2 })
          hrun0 hsound0 hcfgBase haddrs4 hroutes4 hroutes6
          hrun2 hinv_rel2Cap hinv6_rel hkept2 (le_of_eq hnow2.symm) hAt2 (Or.inr hnow_eq_clk)
        exact ⟨sRel2, es', hrel_p, ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩
      rcases hbu with rfl | ⟨pr, dg, hu_eq, rfl⟩
      · cases hu : hd.u with
        | ProbeDue _ _ =>
          exfalso; rcases hd.outcome with ⟨_, _, _, _, _, _, hru⟩ | ⟨_, _, _, _, ⟨_, _, _, hru⟩, _⟩ <;> rw [hu] at hru <;> exact hru
        | Upward up =>
          cases up with
          | Error pr e =>
            obtain ⟨sRel2Sh, owe2, hrel_snSh, hinv_rel20, _, hsame2, _⟩ := v4_held_evolved_release (plain4 := plain4) hd now (some none)
            obtain ⟨hsRel2_hostSh, howe2_nil⟩ := hsame2 (Or.inr rfl)
            obtain ⟨sRel2, hrel_sn, hSix2, hLim2, hSh2⟩ :=
              sixLim_transport_state (f := fun s0 => (ipTakes R MB).HoldsInst.release s0 now (some none))
                (fun s0 x lim => ip_release_sixLim mem s0 now (some none) x lim) hrel_snSh
            have hinv_rel2Sh : IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 (withShadowSix sRel2 e6) (withShadowQSix qRel sRel2.host.six e6) := by
              have h0 : IpEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 sRel2Sh (withShadowQSix qRel s.host.six e6) := by
                simpa [howe2_nil, hflt, qRel, withShadowQSix] using hinv_rel20
              simpa only [hSh2, hSix2] using h0.toNative
            have hinv_rel2Cap : IpNativeCapInv c e4 e6 r4 r6 st.groups4 st.groups6 sRel2 qRel :=
              { shadowInv := hinv_rel2Sh
                sixLen := by rw [hSix2]; exact hSixLen
                sixValid := by show ∀ e ∈ sRel2.host.six.addresses.val.take sRel2.host.six.len.val, _; rw [hSix2]; exact hSixValid
                six := by
                  show SixCapRel (stackV6Cap sRel2) sRel2.host.six e6 c.gateway6 st.q.six
                  have hCapEq : stackV6Cap sRel2 = stackV6Cap s := by unfold stackV6Cap; rw [hLim2]
                  rw [hCapEq, hSix2]; exact hSixCap }
            have hsRel2_now : sRel2.host.now = s.host.now := by
              have h1 : (withShadowSix sRel2 e6).host.now = sRel2Sh.host.now := congrArg (fun u => u.host.now) hSh2
              change (withShadowSix sRel2 e6).host.now = _; rw [h1, hsRel2_hostSh]; rfl
            let evE : IpEvolvedEv := .normal (.errorBack pr.val (RfcFormIpReading.ipErrorOf e))
            have hrun2a : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
                ((l ++ [.normal ev_comp]) ++ [evE]) { st with q := qRel } :=
              .snoc hrun_comp (IpEvolvedStep.normal id qRel (by intro hr; cases hr) rfl)
            have hrun2 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
                (l ++ [.normal ev_comp, evE]) { st with q := qRel } := by simpa [List.append_assoc] using hrun2a
            have hrunInit2 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ ((l ++ [.normal ev_comp]) ++ [evE]) { st with q := qRel } :=
              runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun2a
            have hkept2 : Kept r RfcFormIpReading.ipReading (l ++ [.normal ev_comp, evE])
                (h ++ [.up (.record hd.u), .above (.refusal (.Neither (.Upward (.Error pr e))))]) := by
              rw [show l ++ [.normal ev_comp, evE] = (l ++ [.normal ev_comp]) ++ [evE] by simp,
                  show h ++ [.up (.record hd.u), .above (.refusal (.Neither (.Upward (.Error pr e))))] =
                    (h ++ [.up (.record hd.u)]) ++ [.above (.refusal (.Neither (.Upward (.Error pr e))))] by simp]
              exact ipNativeCap_kept_snoc hrunInit2 hkept_up rfl
                (by simp [ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps, evE, tookAbove, RfcFormIpReading.ipReading]) .nil .nil
            have hAt2 : r.At (r.clock l now) [.normal ev_comp, evE] := by
              intro y hy ty hty; simp at hy; rcases hy with rfl | rfl
              · exact hAt_comp _ (List.mem_singleton.mpr rfl) ty hty
              · cases hty
            have hnow2 : sRel2.host.now.val = r.latest (l ++ [.normal ev_comp, evE]) := by
              rw [show l ++ [.normal ev_comp, evE] = (l ++ [.normal ev_comp]) ++ [evE] by simp,
                  IpLayerTop.latest_append, cap_ev_latest_none _ rfl, Nat.max_zero, ← hnow_comp, hsRel_now, hsRel2_now]
            obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeCap_close_le (s' := sRel2) (st' := { st with q := qRel })
              hrun0 hsound0 hcfgBase haddrs4 hroutes4 hroutes6
              hrun2 hinv_rel2Cap hinv6_rel hkept2 (le_of_eq hnow2.symm) hAt2 (Or.inr (by rw [hsRel2_now, hclk_eq]))
            exact ⟨none, cap_held_refused_err s pr e, sRel2, es', hrel_sn,
              by rw [hu] at atSt'; exact ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩
          | Transport pr dg =>
            obtain ⟨s'', es', hrel_p, hrel', hAt', hOn'⟩ := href4 pr dg .Protocol (.Neither (.Upward (.Transport pr dg))) hu
              (by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
            exact ⟨some .Protocol, cap_held_refused_proto s pr dg, s'', es', hrel_p,
              by rw [hu] at hrel'; exact hrel', hAt', hOn'⟩
      · obtain ⟨s'', es', hrel_p, hrel', hAt', hOn'⟩ := href4 pr dg .Port (.Refused ⟨dg⟩) hu_eq
          (by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
        exact ⟨some .Port, cap_held_refused_port s dg, s'', es', hrel_p, hrel', hAt', hOn'⟩

/-- `Machines.Calls.HeldThen` for a completed IPv6 reassembly on
`IpNativeCapEvolvedRel` for `576 ≤ c₀.mtu.val`. -/
theorem ipNativeCapEvolvedRel_heldThen_v6
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (_h576 : 576 ≤ c₀.mtu.val)
    (hcfgBase : c = { st.settings c₀ with gateway4 := st.gateway4, gateway6 := c.gateway6 })
    (haddrs4 : st.addrs4 = e4) (hroutes4 : st.routes4 = r4) (hroutes6 : st.routes6 = r6)
    (hruns : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀) l st)
    (hkept : Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)
    (hnow_eq : s.host.now.val = (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest l)
    (hnow_ge : min now.val (U64.max - 1) ≤ s.host.now.val)
    (hSixLen : s.host.six.len.val ≤ 8)
    (hSixValid : ∀ e ∈ s.host.six.addresses.val.take s.host.six.len.val,
      e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1)
    (hSixCap : SixCapRel (stackV6Cap s) s.host.six e6 c.gateway6 st.q.six)
    (hd : V6HeldEvolved c e4 e6 r4 r6 st.groups4 st.groups6 (withShadowSix s e6) (withShadowQSix st.q s.host.six e6))
    (places : IpPlaces six₀ s := by ip_places) :
    Machines.Calls.HeldThen (ipTakes R MB) (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀)
      RfcFormIpReading.ipBackUp (IpNativeCapEvolvedRel c₀ e4₀ g4 g6 six₀ ctor) s l h now := by
  let mem := ipMem R MB
  set r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
  have hrun0 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ l st :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hruns
  have hclk_eq : r.clock l now = s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, ← hnow_eq]; omega
  obtain ⟨r', hrel_post⟩ := reasm_release_spec mem hd.rCfg s.reasm
    (st.q.reasm.filter (fun e => decide (e.1 ≠ hd.k))) hd.idx hd.k hd.heldInv
  let qRel : Whole.State := { st.q with reasm := st.q.reasm.filter (fun e => decide (e.1 ≠ hd.k)), held := none }
  have hinv_relSh : IpEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 { withShadowSix s e6 with reasm := r' } (withShadowQSix qRel s.host.six e6) :=
    hd.inv_on_free r' hrel_post.inv hrel_post.count_eq hrel_post.data_max_eq hrel_post.holding_count
  have hinv_relCap : IpNativeCapInv c e4 e6 r4 r6 st.groups4 st.groups6 { s with reasm := r' } qRel :=
    { shadowInv := hinv_relSh.toNative, sixLen := hSixLen, sixValid := hSixValid, six := hSixCap }
  have hhc : st.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    have hSh := hostsOfConfig_now (e4 := e4) (g4 := st.groups4) (g6 := st.groups6) (six₀ := st.q.six)
      hcfgBase hinv_relSh.six (hinv_relSh.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 hcfgBase))) hinv_relSh.loopback hinv_relSh.timeout4
    have hHeld : st.q.six.held = (shadowQSixOf e6 s.host.six).held := hSixCap.held
    have hDef : st.q.six.defaultRouter = (shadowQSixOf e6 s.host.six).defaultRouter := by
      unfold Whole.Six.defaultRouter shadowQSixOf; rw [hSixCap.gateway, hSixCap.router]
    unfold Whole.Hosts.now at hSh; unfold IpEvolvedState.hostConfig IpEvolvedState.hosts Whole.Hosts.now
    rw [haddrs4, hHeld, hDef]; exact hSh
  have hsound0 : ∀ k0 r0, (k0, r0) ∈ st.q.reasm → (¬ ∃ n z, Finished r0 n z) → IpLayerRuns.Sound r0 := by
    intro k0 r0 hm hunf
    by_cases hkeq : k0 = hd.k
    · subst hkeq
      have hreq := cap_pairwise_unique_val (ipNativeEvolvedRuns_specInv hrun0).1 hm hd.memQ
      subst hreq; exact False.elim (hunf ⟨hd.n, hd.z, hd.finished⟩)
    · exact hinv_relSh.sound k0 r0 (List.mem_filter.mpr ⟨hm, decide_eq_true hkeq⟩)
  obtain ⟨ss, _, hsl⟩ := hd.heldInv.wf.memSlices
  obtain ⟨hvl, hv6_sl, hcast_sl⟩ := hd.slotV6 ss hsl.slots_ref
  obtain ⟨_, hslot_ok⟩ := reasm_slot_spec mem s.reasm hd.idx hd.heldInv.wf hd.idxLt ss hsl.slots_ref
  have hlt : hd.idx < s.reasm.count := hd.idxLt
  have hunit' : reasm.Reassembly.unit mem s.reasm hd.idx = ok hd.unit := hd.unitOk
  have hHold : s.reasm.holding = hd.idx := hd.holdingEq
  have hheld_ok : (ipTakes R MB).held s = ok (some hd.u) := by
    have hge_f : ¬ (hd.idx ≥ s.reasm.count) := Nat.not_le.mpr hd.idxLt
    obtain ⟨sl, hsl_ok, hsl_eq⟩ := ok_of_spec (Slice.index_usize_spec ss hd.idx (by simpa [Slice.length] using hvl))
    change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held mem s = _
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held
    rw [hHold]; simp only [hge_f, ↓reduceIte, hunit', bind_ok]
    have hRef : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss := hsl.slots_ref
    rw [hRef, bind_ok, hsl_ok, bind_ok, bind_ok, hsl_eq, hv6_sl, hcast_sl]; exact hd.heldOk
  have hrel_none : (ipTakes R MB).HoldsInst.release s now none = ok { s with reasm := r' } := by
    change Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now none = _
    unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
    rw [hHold]; simp only [hlt, ↓reduceIte, hslot_ok, bind_ok, hunit', hrel_post.ok_eq]
  have hrel_sn : (ipTakes R MB).HoldsInst.release s now (some none) = ok { s with reasm := r' } := by
    change Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now (some none) = _
    unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
    rw [hHold]; simp only [hlt, ↓reduceIte, hslot_ok, bind_ok, hunit', hrel_post.ok_eq]
  obtain ⟨ev_comp, u', hstep_compSh, hcomp_bel, hcomp_abv, hcomp_up, hcomp_dwn, hcomp_tm, hru_comp, htr6_opt⟩ :
      ∃ ev_comp u',
        Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices (withShadowQSix st.q s.host.six e6) ev_comp (withShadowQSix qRel s.host.six e6) ∧
        ipEvolvedBelow c₀ (.normal ev_comp) = [] ∧ ipEvolvedAbove c₀ (.normal ev_comp) = [] ∧
        ipEvolvedUp c₀ (.normal ev_comp) = [u'] ∧ ipEvolvedDown c₀ (.normal ev_comp) = [] ∧
        (ipEvolvedTime c₀ (.normal ev_comp) = none ∨ ipEvolvedTime c₀ (.normal ev_comp) = some s.host.now.val) ∧
        ReadUp6 hd.u u' ∧
        (∀ pr' dg', hd.u = .Upward (.Transport pr' dg') →
          wire dg'.packet.val = wire hd.unit.val ∧ dg'.link = hd.cast ∧
          (∃ pr0 pos0, Accepted6 (hostOf c e4 e6 st.groups4 st.groups6) (wire hd.unit.val) pr0 pos0) ∧
          limit6 (wire hd.unit.val) ≤ U32.max) := by
    have hHeldEq : st.q.held = some hd.k := hd.heldEq
    rcases hd.outcome with ⟨pr, rec6, hrecv, hno58, hru, htr_eq⟩ | ⟨pos, out, pr, x, hacc58, hrecv, hru, hans, _⟩
    · refine ⟨.completeReasm6 hd.k (wire hd.unit.val) (castOf hd.cast != .unicast) (.transport pr rec6),
        .upward (.transport pr rec6),
        ⟨hd.r, hd.n, hd.z, hd.body, hd.code, hd.memQ, hd.kV6, hd.notAbandoned, hd.notTooLong,
          hd.finished, hd.reasmBody, hd.reasmEcn, hd.fullEq, hd.linkEq, hrecv, hno58, by simp [qRel, withShadowQSix, hHeldEq]⟩,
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
          st.q.paths, st.q.sent6Frag, hacc58, hans (withShadowQSix st.q s.host.six e6) s.host.now.val st.q.paths st.q.sent6 st.q.sent6Frag,
          by simp [qRel, withShadowQSix, hHeldEq]⟩,
        rfl, rfl, hup_eq, rfl, Or.inr rfl, hru, fun pr' dg' hu_eq => by
          exfalso; rw [hu_eq] at hru; cases out with | none => exact hru | error _ _ => exact hru | transport _ _ => cases hrecv⟩
  obtain ⟨_, hstep_comp⟩ := wholeStep_lift_six hstep_compSh st.q.six
  have hstep_drop : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q (.releaseHeld s.host.now.val hd.k) qRel :=
    ⟨hd.heldEq, hd.r, hd.n, hd.z, st.q.paths, st.q.pmtu4, hd.memQ, hd.finished,
      by simp [RfcFormIpReading.ipHostChoices], by simp [RfcFormIpReading.ipHostChoices], by simp [qRel]⟩
  have hrun_comp : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
      (l ++ [.normal ev_comp]) { st with q := qRel } :=
    .snoc hruns (IpEvolvedStep.normal (Whole.not_setsHost_of_above_nil hcomp_abv) qRel (Whole.not_reconfig_of_below_nil (H := hostsOfConfig c₀ c₀.gateway4 [] [] [] ⟨[], [], none, none⟩) (ch := ipChoices) hcomp_bel hcomp_abv)
      (by change Whole.Step (st.hostConfig c₀) ipChoices st.q ev_comp qRel; rw [hhc]; exact hstep_comp))
  have hrunInit_comp : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.normal ev_comp]) { st with q := qRel } :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun_comp
  have hnow_comp : s.host.now.val = r.latest (l ++ [.normal ev_comp]) := by
    rw [IpLayerTop.latest_append, ← hnow_eq]
    rcases hcomp_tm with htn | hts
    · rw [cap_ev_latest_none _ htn]; simp
    · rw [cap_ev_latest_some _ _ hts, Nat.max_self]
  constructor
  · let evD : IpEvolvedEv := .normal (.releaseHeld s.host.now.val hd.k)
    have hrunD : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀) (l ++ [evD]) { st with q := qRel } :=
      .snoc hruns (IpEvolvedStep.normal id qRel (by intro hr; cases hr)
        (by change Whole.Step (st.hostConfig c₀) ipChoices st.q _ qRel; rw [hhc]; exact hstep_drop))
    have hrunInitD : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [evD]) { st with q := qRel } :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrunD
    have hkeptD := ipNativeCap_kept_snoc (xs := [.released]) hrunInitD hkept rfl rfl .nil .nil
    have hAtD : r.At (r.clock l now) [evD] := by
      intro x hx tx htx; simp at hx; subst hx; change some s.host.now.val = some tx at htx; injection htx with htx; omega
    have hnowD : s.host.now.val = r.latest (l ++ [evD]) := by
      rw [IpLayerTop.latest_append, cap_ev_latest_some _ s.host.now.val rfl, ← hnow_eq, Nat.max_self]
    obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeCap_close_le (s' := { s with reasm := r' }) (st' := { st with q := qRel })
      hrun0 hsound0 hcfgBase haddrs4 hroutes4 hroutes6
      hrunD hinv_relCap hd.reasm6Inv hkeptD (le_of_eq hnowD.symm) hAtD (Or.inr hclk_eq.symm)
    exact ⟨{ s with reasm := r' }, es', hrel_none, ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩
  · refine ⟨some hd.u, hheld_ok, fun x hx => ?_⟩
    injection hx with hx; subst hx
    have hkept_up := ipNativeCap_kept_snoc (xs := [.up (.record hd.u)]) hrunInit_comp hkept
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
    · obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeCap_close_le (s' := { s with reasm := r' }) (st' := { st with q := qRel })
        hrun0 hsound0 hcfgBase haddrs4 hroutes4 hroutes6
        hrun_comp hinv_relCap hd.reasm6Inv hkept_up (le_of_eq hnow_comp.symm) hAt_comp (Or.inr hclk_eq.symm)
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
          ∃ s'' es', (ipTakes R MB).HoldsInst.release s now (some (some which)) = ok s'' ∧
            IpNativeCapEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s'' (l ++ es') (h ++ [.up (.record hd.u), .above (.refusal why')]) ∧
            r.At (r.clock l now) es' ∧ Machines.Calls.OnTime r l es' (r.clock l now) (r.clock l now) := by
        intro pr dg which why' hu_eq habv_eq
        obtain ⟨hw_dg, hcast_dg, hacc0, hlim32⟩ := htr6_opt pr dg hu_eq
        obtain ⟨eff, h_tick, htp⟩ := host_tick_val mem (withShadowSix s e6).host now
        have heff_val : eff.val = s.host.now.val := by
          have hNowMax : s.host.now.val < U64.max := hinv_relSh.nowBelowMax
          have hEv : eff.val = max s.host.now.val (min now.val (U64.max - 1)) := htp.eff_val
          omega
        have hht := htp.host_eq; subst hht
        have hinv_t := hinv_relSh.with_now (now' := eff) (by change s.host.now.val ≤ eff.val; omega)
          (by rw [heff_val]; exact hinv_relSh.nowBelowMax)
        obtain ⟨h2Sh, owe, sg6, q2Sh, href⟩ := v6_refused_evolved
          { withShadowSix s e6 with host := { (withShadowSix s e6).host with now := eff }, reasm := r' }
          (withShadowQSix qRel s.host.six e6) eff hd.cast hd.unit which hinv_t rfl hacc0 hlim32
        have hrun_relSh : (ipTakes R MB).HoldsInst.release (withShadowSix s e6) now (some (some which)) =
            ok { withShadowSix s e6 with host := h2Sh, reasm := r' } := by
          have hrr : v6.refused mem { (withShadowSix s e6).host with now := eff } eff hd.cast hd.unit which = ok h2Sh := href.refused_ok
          have hltSh : hd.idx < (withShadowSix s e6).reasm.count := hlt
          have hslotSh : reasm.Reassembly.slot mem (withShadowSix s e6).reasm hd.idx = ok ss.val[hd.idx.val] := hslot_ok
          have hunitSh : reasm.Reassembly.unit mem (withShadowSix s e6).reasm hd.idx = ok hd.unit := hunit'
          change Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem (withShadowSix s e6) now (some (some which)) = _
          unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
          rw [hd.holdingEq]; simp only [hltSh, ↓reduceIte, hslotSh, bind_ok, hunitSh]
          rw [hv6_sl, hcast_sl, htp.run, bind_ok]
          change (do let h' ← v6.refused mem { (withShadowSix s e6).host with now := eff } eff hd.cast hd.unit which
                     let rx ← reasm.Reassembly.release mem s.reasm
                     ok { withShadowSix s e6 with host := h', reasm := rx }) = _
          rw [hrr, bind_tc_ok, hrel_post.ok_eq, bind_tc_ok]
        obtain ⟨s'', hrun_rel, hSix2, hLim2, hSh2⟩ :=
          sixLim_transport_state (f := fun s0 => (ipTakes R MB).HoldsInst.release s0 now (some (some which)))
            (fun s0 x lim => ip_release_sixLim mem s0 now (some (some which)) x lim) hrun_relSh
        let wEv : Whole.Ev := .handBack6 (r.clock l now) (wire hd.unit.val) (castOf hd.cast)
          (match (generalizing := false) which with | .Protocol => .noTransport | .Port => .noPort) owe
        let evH : IpEvolvedEv := .routed wEv (r.clock l now) none sg6
        have hstepSh : Whole.Step (hostConfigWithStatic (hostOf c e4 e6 st.groups4 st.groups6) none sg6) ipChoices
            (withShadowQSix qRel s.host.six e6) wEv q2Sh := by
          dsimp only [wEv]; rw [hclk_eq, ← heff_val]; cases which <;> exact href.step
        obtain ⟨hq2Six, hstep⟩ := wholeStep_lift_six hstepSh st.q.six
        let q2 : Whole.State := { q2Sh with six := st.q.six }
        have hstep_ev : IpNativeEvolvedStep c₀ { st with q := qRel } evH { st with q := q2 } := by
          refine ⟨by simp [wEv, Whole.Ev.SetsHost], by simp [wEv, Whole.Ev.Reconfig], Or.inr rfl, (fun _ h => by cases h), ?_, q2, ?_, rfl⟩
          · intro gw hgw; rw [hclk_eq, ← heff_val, hroutes6]; exact href.route_ok gw hgw
          · have hhc' : ({ st with q := qRel } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := hhc
            rw [hhc']; exact hstep
        have hrun2a : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
            ((l ++ [.normal ev_comp]) ++ [evH]) { st with q := q2 } := .snoc hrun_comp hstep_ev
        have hrun2 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
            (l ++ [.normal ev_comp, evH]) { st with q := q2 } := by simpa [List.append_assoc] using hrun2a
        have hrunInit2 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ ((l ++ [.normal ev_comp]) ++ [evH]) { st with q := q2 } :=
          runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun2a
        have hkept2 : Kept r RfcFormIpReading.ipReading (l ++ [.normal ev_comp, evH])
            (h ++ [.up (.record hd.u), .above (.refusal why')]) := by
          rw [show l ++ [.normal ev_comp, evH] = (l ++ [.normal ev_comp]) ++ [evH] by simp,
              show h ++ [.up (.record hd.u), .above (.refusal why')] = (h ++ [.up (.record hd.u)]) ++ [.above (.refusal why')] by simp]
          exact ipNativeCap_kept_snoc hrunInit2 hkept_up rfl
            (by rw [habv_eq, hw_dg, hcast_dg]; simp [ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps, evH, wEv]) .nil .nil
        have hAt2 : r.At (r.clock l now) [.normal ev_comp, evH] := by
          intro y hy ty hty; simp at hy; rcases hy with rfl | rfl
          · exact hAt_comp _ (List.mem_singleton.mpr rfl) ty hty
          · change some (r.clock l now) = some ty at hty; injection hty with hty; exact hty.symm
        have hs''Now : s''.host.now.val = r.clock l now := by
          have h1 : (withShadowSix s'' e6).host.now = h2Sh.now := congrArg (fun u => u.host.now) hSh2
          change (withShadowSix s'' e6).host.now.val = _; rw [h1, href.core.now_eq, heff_val, hclk_eq]
        have hnow2 : s''.host.now.val = r.latest (l ++ [.normal ev_comp, evH]) := by
          rw [show l ++ [.normal ev_comp, evH] = (l ++ [.normal ev_comp]) ++ [evH] by simp,
              IpLayerTop.latest_append, cap_ev_latest_some _ (r.clock l now) rfl, ← hnow_comp, hs''Now, hclk_eq, Nat.max_self]
        have hInv2Cap : IpNativeCapInv c e4 e6 r4 r6 st.groups4 st.groups6 s'' q2 :=
          hinv_relCap.of_shadowStep (s' := s'') (qSh' := q2Sh) hSix2 hLim2 hq2Six (hSh2.symm ▸ href.inv.toNative)
        obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeCap_close_le (s' := s'') (st' := { st with q := q2 })
          hrun0 hsound0 hcfgBase haddrs4 hroutes4 hroutes6
          hrun2 hInv2Cap (by change ReasmV6Inv _ q2Sh.reasm; rw [href.reasm_eq]; exact hd.reasm6Inv)
          hkept2 (le_of_eq hnow2.symm) hAt2 (Or.inr hs''Now)
        exact ⟨s'', es', hrun_rel, ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩
      rcases hbu with rfl | ⟨pr, dg, hu_eq, rfl⟩
      · cases hu : hd.u with
        | ProbeDue _ _ =>
          exfalso; rcases hd.outcome with ⟨_, _, _, _, hru, _⟩ | ⟨_, _, _, _, _, _, hru, _, _⟩ <;> rw [hu] at hru <;> exact hru
        | Upward up =>
          cases up with
          | Error pr e =>
            let evE : IpEvolvedEv := .normal (.errorBack pr.val (RfcFormIpReading.ipErrorOf e))
            have hrun2a : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
                ((l ++ [.normal ev_comp]) ++ [evE]) { st with q := qRel } :=
              .snoc hrun_comp (IpEvolvedStep.normal id qRel (by intro hr; cases hr) rfl)
            have hrun2 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
                (l ++ [.normal ev_comp, evE]) { st with q := qRel } := by simpa [List.append_assoc] using hrun2a
            have hrunInit2 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ ((l ++ [.normal ev_comp]) ++ [evE]) { st with q := qRel } :=
              runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun2a
            have hkept2 : Kept r RfcFormIpReading.ipReading (l ++ [.normal ev_comp, evE])
                (h ++ [.up (.record hd.u), .above (.refusal (.Neither (.Upward (.Error pr e))))]) := by
              rw [show l ++ [.normal ev_comp, evE] = (l ++ [.normal ev_comp]) ++ [evE] by simp,
                  show h ++ [.up (.record hd.u), .above (.refusal (.Neither (.Upward (.Error pr e))))] =
                    (h ++ [.up (.record hd.u)]) ++ [.above (.refusal (.Neither (.Upward (.Error pr e))))] by simp]
              exact ipNativeCap_kept_snoc hrunInit2 hkept_up rfl
                (by simp [ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps, evE, tookAbove, RfcFormIpReading.ipReading]) .nil .nil
            have hAt2 : r.At (r.clock l now) [.normal ev_comp, evE] := by
              intro y hy ty hty; simp at hy; rcases hy with rfl | rfl
              · exact hAt_comp _ (List.mem_singleton.mpr rfl) ty hty
              · cases hty
            have hnow2 : s.host.now.val = r.latest (l ++ [.normal ev_comp, evE]) := by
              rw [show l ++ [.normal ev_comp, evE] = (l ++ [.normal ev_comp]) ++ [evE] by simp,
                  IpLayerTop.latest_append, cap_ev_latest_none _ rfl, Nat.max_zero, ← hnow_comp]
            obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeCap_close_le (s' := { s with reasm := r' }) (st' := { st with q := qRel })
              hrun0 hsound0 hcfgBase haddrs4 hroutes4 hroutes6
              hrun2 hinv_relCap hd.reasm6Inv hkept2 (le_of_eq hnow2.symm) hAt2 (Or.inr hclk_eq.symm)
            exact ⟨none, cap_held_refused_err s pr e, { s with reasm := r' }, es', hrel_sn,
              by rw [hu] at atSt'; exact ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩
          | Transport pr dg =>
            obtain ⟨s'', es', hrel_p, hrel', hAt', hOn'⟩ := href_trans pr dg .Protocol (.Neither (.Upward (.Transport pr dg))) hu
              (by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
            exact ⟨some .Protocol, cap_held_refused_proto s pr dg, s'', es', hrel_p,
              by rw [hu] at hrel'; exact hrel', hAt', hOn'⟩
      · obtain ⟨s'', es', hrel_p, hrel', hAt', hOn'⟩ := href_trans pr dg .Port (.Refused ⟨dg⟩) hu_eq
          (by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
        exact ⟨some .Port, cap_held_refused_port s dg, s'', es', hrel_p, hrel', hAt', hOn'⟩

/-- Transport `OwesPrepare ∨ HeldBack` from `withShadowSix s e6` back to `s`. -/
theorem cap_owesOrHeldBack_of_shadow {s : StackDriven.IpState R MB} {e6 : List Cidr6} {now : U64}
    (h : OwesPrepare (ipTakes R MB) (withShadowSix s e6) now ∨
      HeldBack (ipTakes R MB) (withShadowSix s e6) now) :
    OwesPrepare (ipTakes R MB) s now ∨ HeldBack (ipTakes R MB) s now := by
  rcases h with ⟨hd, sSh', hPrepSh⟩ | ⟨s1Sh, hUnbSh, hd, s2Sh, hPrepSh⟩
  · obtain ⟨s', hPrep, _, _, _⟩ :=
      sixLim_transport (f := fun s0 => (ipTakes R MB).LayerInst.prepare s0 now)
        (fun s0 x lim => ip_layer_prepare_sixLim (ipMem R MB) s0 now x lim) hPrepSh
    exact Or.inl ⟨hd, s', hPrep⟩
  · have hUnbEq := IpEffect.ip_unblocked_effect (ipMem R MB) (withShadowSix s e6)
    have hs1Eq : s1Sh = { withShadowSix s e6 with deferred_at := core.num.U64.MAX, retry := none } :=
      Result.ok_injective (hUnbSh.symm.trans hUnbEq)
    subst hs1Eq
    have hPrepSh' : (ipTakes R MB).LayerInst.prepare
        (withShadowSix { s with deferred_at := core.num.U64.MAX, retry := none } e6) now = ok (some hd, s2Sh) :=
      hPrepSh
    obtain ⟨s2, hPrep, _, _, _⟩ :=
      sixLim_transport (f := fun s0 => (ipTakes R MB).LayerInst.prepare s0 now)
        (fun s0 x lim => ip_layer_prepare_sixLim (ipMem R MB) s0 now x lim) hPrepSh'
    exact Or.inr ⟨_, IpEffect.ip_unblocked_effect (ipMem R MB) s, hd, s2, hPrep⟩

/-- Lift `Whole.controlOnly` on `hostOf c e4 e6 g4 g6` to `(ipNativeEvolvedRfc ...).controlOnly l`. -/
theorem controlOnly_of_capAt
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (atSt : IpNativeCapEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    {b : Whole.Below} (hCtrl : Whole.controlOnly (hostOf c e4 e6 st.groups4 st.groups6) [] b) :
    (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).controlOnly l b := by
  intro st' hRun'
  rw [ipNativeEvolvedRuns_hostConfig_det hRun' atSt.runsInit, atSt.hostConfig_eq]; exact hCtrl

/-- Unfinished reassemblies on `IpNativeCapEvolvedAt`. -/
theorem IpNativeCapEvolvedAt.unfinished
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (atSt : IpNativeCapEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    ∀ e ∈ st.q.reasm, ¬ ∃ n z, Finished e.2 n z := by
  intro kr hkr ⟨n, z, hfin⟩
  have hsp := (ipNativeEvolvedRuns_specInv atSt.runsInit).2 kr.1 kr.2 n z hkr hfin
  have hNone : st.q.held = none := atSt.inv.shadowInv.heldNone
  rw [hNone] at hsp; simp at hsp

theorem cap_kept_pending_below
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {l : List IpEvolvedEv} {h : List IpEv} (b : fictionet_interface_packets.ToIp (Slice U8))
    (hk : Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h) :
    Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l (h ++ [.offered b]) := by
  refine ⟨hk.1, ?_, ?_, ?_, ?_⟩
  · simpa [tookBelow_append, tookBelow] using hk.below
  · simpa [tookAbove_append, tookAbove] using hk.above
  · simpa [ups, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, Machines.Calls.Ev.asUp] using hk.up
  · simpa [downs, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, Machines.Calls.Ev.asDown] using hk.down

theorem cap_onTime_of_own_drop
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {l es : List IpEvolvedEv} {evD : IpEvolvedEv} {t : Nat}
    (h576 : 576 ≤ c₀.mtu.val)
    (hsil : ipEvolvedBelow c₀ evD = [] ∧ ipEvolvedAbove c₀ evD = [])
    (hAtD : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At t [evD])
    (hOn : OnTime (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) l (es ++ [evD]) t t) :
    OnTime (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) l es t t := by
  rw [ipNativeEvolvedRfc_eq_evolved_of_ge_96 (by omega)] at hAtD hOn ⊢
  exact ipEvolved_onTime_of_own_drop hsil hAtD hOn

end CapArriveHeld

end StackGlue.Poll
