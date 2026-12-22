import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Reasm

/-! `Machines.Calls.HeldThen` for completed low-MTU IPv6 reassemblies
(`V6HeldNative`) directly on `IpNativeEvolvedRel` against `ipNativeEvolvedRfc`
and `RfcFormIpReading.ipReading`, using `v6_refused_eq_host_of_v6_len_zero`
for silent transport refusals. -/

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

section NativeArrivalLowMtuV6Held

variable {R MB : Usize}

private theorem ip_held_refused_error_low (s : StackDriven.IpState R MB)
    (pr : U8) (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    (ipTakes R MB).held_refused s (.Neither (.Upward (.Error pr e))) = ok none := by
  change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
    (ipMem R MB) s (.Neither (.Upward (.Error pr e))) = ok none
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
  simp only [refusal_of, bind_ok]

private theorem ip_held_refused_proto_low (s : StackDriven.IpState R MB)
    (pr : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8)) :
    (ipTakes R MB).held_refused s (.Neither (.Upward (.Transport pr dg))) = ok (some .Protocol) := by
  change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
    (ipMem R MB) s (.Neither (.Upward (.Transport pr dg))) = ok (some .Protocol)
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
  simp only [refusal_of, bind_ok]; rfl

private theorem ip_held_refused_port_low (s : StackDriven.IpState R MB)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8)) :
    (ipTakes R MB).held_refused s (.Refused ⟨dg⟩) = ok (some .Port) := by
  change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
    (ipMem R MB) s (.Refused ⟨dg⟩) = ok (some .Port)
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
  simp only [refusal_of, bind_ok]; rfl

/-- `Machines.Calls.HeldThen` for a completed low-MTU IPv6 reassembly
(`V6HeldNative`) directly on `IpNativeEvolvedRel` against `ipNativeEvolvedRfc`. -/
theorem ipNativeEvolvedRel_heldThen_v6_of_lt_1280
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (hlt : c₀.mtu.val < 1280)
    (hcfgBase : c = { st.settings c₀ with gateway4 := st.gateway4, gateway6 := c.gateway6 })
    (haddrs4 : st.addrs4 = e4) (hroutes4 : st.routes4 = r4) (hroutes6 : st.routes6 = r6)
    (hruns : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀) l st)
    (hkept : Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)
    (hnow_eq : s.host.now.val = (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest l)
    (hnow_ge : min now.val (U64.max - 1) ≤ s.host.now.val)
    (hd : V6HeldNative c e4 e6 r4 r6 st.groups4 st.groups6 s st.q)
    (places : IpPlaces six₀ s := by ip_places) :
    Machines.Calls.HeldThen (ipTakes R MB) (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀)
      RfcFormIpReading.ipBackUp (IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor) s l h now := by
  let mem := ipMem R MB
  set r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
  have hMtu : c.mtu = c₀.mtu := by rw [hcfgBase]
  have hrun0 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ l st :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hruns
  have hclk_eq : r.clock l now = s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, ← hnow_eq]; omega
  obtain ⟨r', hrel_post⟩ := reasm_release_spec mem hd.rCfg s.reasm
    (st.q.reasm.filter (fun e => decide (e.1 ≠ hd.k))) hd.idx hd.k hd.heldInv
  let qRel : Whole.State := { st.q with reasm := st.q.reasm.filter (fun e => decide (e.1 ≠ hd.k)), held := none }
  have hinv_rel : IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 { s with reasm := r' } qRel :=
    hd.inv_on_free r' hrel_post.inv hrel_post.count_eq hrel_post.data_max_eq hrel_post.holding_count
  obtain ⟨he6, hv6z⟩ := hinv_rel.e6_nil_and_v6_len_zero_of_lt_1280 (by rw [hMtu]; exact hlt)
  obtain ⟨s6, hs6, _, _⟩ := hinv_rel.addr6
  have hhc : st.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts; rw [haddrs4]; exact hostsOfConfig_now hcfgBase hinv_rel.six (hinv_rel.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 hcfgBase))) hinv_rel.loopback hinv_rel.timeout4
  have hsound0 : ∀ k0 r0, (k0, r0) ∈ st.q.reasm → (¬ ∃ n z, Finished r0 n z) → IpLayerRuns.Sound r0 := by
    intro k0 r0 hm hunf
    by_cases hkeq : k0 = hd.k
    · subst hkeq
      have hreq := pairwise_unique_val (ipNativeEvolvedRuns_specInv hrun0).1 hm hd.memQ
      subst hreq; exact False.elim (hunf ⟨hd.n, hd.z, hd.finished⟩)
    · exact hinv_rel.sound k0 r0 (List.mem_filter.mpr ⟨hm, decide_eq_true hkeq⟩)
  obtain ⟨ss, _, hsl⟩ := hd.heldInv.wf.memSlices
  obtain ⟨hvl, hv6_sl, hcast_sl⟩ := hd.slotV6 ss hsl.slots_ref
  obtain ⟨hvl_s, hslot_ok⟩ := reasm_slot_spec mem s.reasm hd.idx hd.heldInv.wf hd.idxLt ss hsl.slots_ref
  have hlt_idx : hd.idx < s.reasm.count := hd.idxLt
  have hunit' : reasm.Reassembly.unit mem s.reasm hd.idx = ok hd.unit := hd.unitOk
  have hheld_ok : (ipTakes R MB).held s = ok (some hd.u) := by
    have hge_f : ¬ (hd.idx ≥ s.reasm.count) := Nat.not_le.mpr hd.idxLt
    obtain ⟨sl, hsl_ok, hsl_eq⟩ := ok_of_spec (Slice.index_usize_spec ss hd.idx (by simpa [Slice.length] using hvl))
    change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held mem s = _
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held
    rw [hd.holdingEq]; simp only [hge_f, ↓reduceIte, hunit', bind_ok]
    rw [hsl.slots_ref, bind_ok, hsl_ok, bind_ok, bind_ok, hsl_eq, hv6_sl, hcast_sl]; exact hd.heldOk
  have hrel_none : (ipTakes R MB).HoldsInst.release s now none = ok { s with reasm := r' } := by
    change Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now none = _
    unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
    rw [hd.holdingEq]; simp only [hlt_idx, ↓reduceIte, hslot_ok, bind_ok, hunit', hrel_post.ok_eq]
  have hrel_sn : (ipTakes R MB).HoldsInst.release s now (some none) = ok { s with reasm := r' } := by
    change Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now (some none) = _
    unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
    rw [hd.holdingEq]; simp only [hlt_idx, ↓reduceIte, hslot_ok, bind_ok, hunit', hrel_post.ok_eq]
  obtain ⟨ev_comp, u', hstep_comp, hcomp_bel, hcomp_abv, hcomp_up, hcomp_dwn, hcomp_tm, hru_comp, htr6_opt⟩ :
      ∃ ev_comp u',
        Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q ev_comp qRel ∧
        ipEvolvedBelow c₀ (.normal ev_comp) = [] ∧ ipEvolvedAbove c₀ (.normal ev_comp) = [] ∧
        ipEvolvedUp c₀ (.normal ev_comp) = [u'] ∧ ipEvolvedDown c₀ (.normal ev_comp) = [] ∧
        (ipEvolvedTime c₀ (.normal ev_comp) = none ∨ ipEvolvedTime c₀ (.normal ev_comp) = some s.host.now.val) ∧
        ReadUp6 hd.u u' ∧
        (∀ pr' dg', hd.u = .Upward (.Transport pr' dg') →
          wire dg'.packet.val = wire hd.unit.val ∧ dg'.link = hd.cast ∧
          (∃ pr0 pos0, Accepted6 (hostOf c e4 e6 st.groups4 st.groups6) (wire hd.unit.val) pr0 pos0)) := by
    rcases hd.outcome with ⟨pr, rec6, hrecv, hno58, hru, htr_eq⟩ | ⟨pos, out, pr, x, hacc58, hrecv, hru, hans, _⟩
    · refine ⟨.completeReasm6 hd.k (wire hd.unit.val) (castOf hd.cast != .unicast) (.transport pr rec6),
        .upward (.transport pr rec6),
        ⟨hd.r, hd.n, hd.z, hd.body, hd.code, hd.memQ, hd.kV6, hd.notAbandoned, hd.notTooLong,
          hd.finished, hd.reasmBody, hd.reasmEcn, hd.fullEq, hd.linkEq, hrecv, hno58, by simp [qRel, hd.heldEq]⟩,
        rfl, rfl, rfl, rfl, Or.inl rfl, hru, fun pr' dg' hu_eq => ?_⟩
      obtain ⟨hw, hc, _⟩ := htr_eq pr' dg' hu_eq
      obtain ⟨pos0, hacc0, _⟩ := hrecv
      exact ⟨hw, hc, ⟨pr, pos0, hacc0⟩⟩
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
  have hrun_comp : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
      (l ++ [.normal ev_comp]) { st with q := qRel } :=
    .snoc hruns (IpEvolvedStep.normal (Whole.not_setsHost_of_above_nil hcomp_abv) qRel (Whole.not_reconfig_of_below_nil (H := hostsOfConfig c₀ c₀.gateway4 [] [] [] ⟨[], [], none, none⟩) (ch := ipChoices) hcomp_bel hcomp_abv)
      (by change Whole.Step (st.hostConfig c₀) ipChoices st.q ev_comp qRel; rw [hhc]; exact hstep_comp))
  have hrunInit_comp : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.normal ev_comp]) { st with q := qRel } :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun_comp
  have hnow_comp : s.host.now.val = r.latest (l ++ [.normal ev_comp]) := by
    rw [IpLayerTop.latest_append, ← hnow_eq]
    rcases hcomp_tm with htn | hts
    · rw [latest_singleton_none r (.normal ev_comp) htn, Nat.max_zero]
    · rw [latest_singleton_some r (.normal ev_comp) s.host.now.val hts, Nat.max_self]
  constructor
  · -- Dropped (`release s now none`)
    let evD : IpEvolvedEv := .normal (.releaseHeld s.host.now.val hd.k)
    have hrunD : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀) (l ++ [evD]) { st with q := qRel } :=
      .snoc hruns (IpEvolvedStep.normal id qRel (by intro hr; cases hr)
        (by change Whole.Step (st.hostConfig c₀) ipChoices st.q _ qRel; rw [hhc]; exact hstep_drop))
    have hrunInitD : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [evD]) { st with q := qRel } :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrunD
    have hkeptD : Kept r RfcFormIpReading.ipReading (l ++ [evD]) (h ++ [.released]) :=
      kept_native_evolved_append hrunInitD hkept
        (by simp [ipEvolvedBelow, evD, tookBelow, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [ipEvolvedAbove, evD, tookAbove, Whole.whole, Machines.Rfc.ofSteps, RfcFormIpReading.ipReading])
        (by simp [ipEvolvedUp, evD, ups, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [ipEvolvedDown, evD, downs, Whole.whole, Machines.Rfc.ofSteps])
    have hAtD : r.At (r.clock l now) [evD] := by
      intro x hx tx htx; simp at hx; subst hx; change some s.host.now.val = some tx at htx; injection htx with htx; omega
    have hnowD : s.host.now.val = r.latest (l ++ [evD]) := by
      rw [IpLayerTop.latest_append, latest_singleton_some _ _ s.host.now.val rfl, ← hnow_eq, Nat.max_self]
    obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeEvolved_close_le (s' := { s with reasm := r' }) (st' := { st with q := qRel })
      hrun0 hsound0 hcfgBase haddrs4 hroutes4 hroutes6
      hrunD hinv_rel hd.reasm6Inv hkeptD (by rw [← hnowD]) hAtD (Or.inr hclk_eq.symm)
    exact ⟨{ s with reasm := r' }, es', hrel_none, ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩
  · refine ⟨some hd.u, hheld_ok, fun x hx => ?_⟩
    injection hx with hx; subst hx
    have hkept_up : Kept r RfcFormIpReading.ipReading (l ++ [.normal ev_comp]) (h ++ [.up (.record hd.u)]) :=
      kept_native_evolved_append hrunInit_comp hkept
        (by simp [hcomp_bel, tookBelow])
        (by simp [hcomp_abv, tookAbove])
        (by simp [hcomp_up, ups]; exact readUp6_to_reading hd.u u' hru_comp)
        (by simp [hcomp_dwn, downs])
    have hAt_comp : r.At (r.clock l now) [.normal ev_comp] := by
      intro y hy ty hty; simp at hy; subst hy
      change ipEvolvedTime c₀ (.normal ev_comp) = some ty at hty
      rcases hcomp_tm with htn | hts
      · rw [htn] at hty; cases hty
      · rw [hts] at hty; injection hty with hty; omega
    constructor
    · obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeEvolved_close_le (s' := { s with reasm := r' }) (st' := { st with q := qRel })
        hrun0 hsound0 hcfgBase haddrs4 hroutes4 hroutes6
        hrun_comp hinv_rel hd.reasm6Inv hkept_up (by rw [← hnow_comp]) hAt_comp (Or.inr hclk_eq.symm)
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
            IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s'' (l ++ es') (h ++ [.up (.record hd.u), .above (.refusal why')]) ∧
            r.At (r.clock l now) es' ∧ Machines.Calls.OnTime r l es' (r.clock l now) (r.clock l now) := by
        intro pr dg which why' hu_eq habv_eq
        obtain ⟨hw_dg, hcast_dg, pr0, pos0, hacc0⟩ := htr6_opt pr dg hu_eq
        obtain ⟨eff, _, htp⟩ := host_tick_val mem s.host now
        have heff_val : eff.val = s.host.now.val := by rw [htp.eff_val]; omega
        have hht := htp.host_eq; subst hht
        have hinv_t := hinv_rel.with_now (now' := eff) (by change s.host.now.val ≤ eff.val; omega)
          (by rw [heff_val]; exact hinv_rel.nowBelowMax)
        have hrr := v6_refused_eq_host_of_v6_len_zero mem { s.host with now := eff } s6 eff hd.cast hd.unit which hs6 hv6z
        have hrun_rel : (ipTakes R MB).HoldsInst.release s now (some (some which)) =
            ok { s with host := { s.host with now := eff }, reasm := r' } := by
          change Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now (some (some which)) = _
          unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
          rw [hd.holdingEq]; simp only [hlt_idx, ↓reduceIte, hslot_ok, bind_ok, hunit', hv6_sl, hcast_sl, htp.run]
          change (do let h' ← v6.refused mem { s.host with now := eff } eff hd.cast hd.unit which
                     let rx ← reasm.Reassembly.release mem s.reasm
                     ok { s with host := h', reasm := rx }) = _
          rw [hrr, bind_tc_ok, hrel_post.ok_eq, bind_tc_ok]
        have hmono_lim : s.host.limit.last.val / 100 ≤ (r.clock l now) / 100 :=
          Nat.div_le_div_right (by have hll : s.host.limit.last.val ≤ s.host.now.val := hinv_rel.limitLeNow; omega)
        have hpast_le : ∀ t ∈ qRel.errors6.map (· / 100), t ≤ (r.clock l now) / 100 := by
          intro t ht; simp only [List.mem_map] at ht; obtain ⟨x, hx, rfl⟩ := ht
          exact le_trans (hinv_rel.limit.past_le_last x hx) hmono_lim
        let hb : HandBack := match which with | .Protocol => .noTransport | .Port => .noPort
        have hhb : HandBack6 (hostOf c e4 e6 st.groups4 st.groups6) ipChoices (r.clock l now) qRel.errors6 (wire hd.unit.val)
            (IpLayerV4.castOf hd.cast != .unicast) hb none := by
          refine ⟨pr0, pos0, hacc0, ?_⟩
          cases which with
          | Protocol =>
            dsimp only [hb]
            exact ⟨.headerError (.nextHeaderUnrecognized 0), none, (fun h => by cases h), (fun _ => ⟨0, rfl⟩),
              ⟨by decide, by decide, hpast_le, hinv_rel.limit.rate_limited, Or.inl (fun h => h)⟩, trivial⟩
          | Port =>
            dsimp only [hb]
            exact ⟨.portUnreachable, none, (fun _ => rfl), (fun h => by cases h),
              ⟨by decide, by decide, hpast_le, hinv_rel.limit.rate_limited, Or.inl (fun h => h)⟩, trivial⟩
        let wEv : Whole.Ev := .handBack6 (r.clock l now) (wire hd.unit.val) (castOf hd.cast) hb none
        have hstep_hb : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices qRel wEv qRel :=
          ⟨Or.inl hhb, by cases qRel; simp [Whole.State.owe]⟩
        let evH : IpEvolvedEv := .normal wEv
        have hrun2a : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
            ((l ++ [.normal ev_comp]) ++ [evH]) { st with q := qRel } :=
          .snoc hrun_comp (IpEvolvedStep.normal id qRel (by intro hr; cases hr)
            (by change Whole.Step (st.hostConfig c₀) ipChoices qRel wEv qRel; rw [hhc]; exact hstep_hb))
        have hrun2 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
            (l ++ [.normal ev_comp, evH]) { st with q := qRel } := by simpa [List.append_assoc] using hrun2a
        have hrunInit2 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ ((l ++ [.normal ev_comp]) ++ [evH]) { st with q := qRel } :=
          runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun2a
        have hkept2 : Kept r RfcFormIpReading.ipReading (l ++ [.normal ev_comp, evH])
            (h ++ [.up (.record hd.u), .above (.refusal why')]) := by
          rw [show l ++ [.normal ev_comp, evH] = (l ++ [.normal ev_comp]) ++ [evH] by simp,
              show h ++ [.up (.record hd.u), .above (.refusal why')] = (h ++ [.up (.record hd.u)]) ++ [.above (.refusal why')] by simp]
          exact kept_native_evolved_append hrunInit2 hkept_up
            (by simp [ipEvolvedBelow, evH, wEv, tookBelow, Whole.whole, Machines.Rfc.ofSteps])
            (by rw [habv_eq, hw_dg, hcast_dg]; cases which <;> simp [ipEvolvedAbove, evH, wEv, hb, Whole.whole, Machines.Rfc.ofSteps])
            (by simp [ipEvolvedUp, evH, wEv, ups, Whole.whole, Machines.Rfc.ofSteps])
            (by simp [ipEvolvedDown, evH, wEv, downs, Whole.whole, Machines.Rfc.ofSteps])
        have hAt2 : r.At (r.clock l now) [.normal ev_comp, evH] := by
          intro y hy ty hty; simp at hy; rcases hy with rfl | rfl
          · exact hAt_comp _ (List.mem_singleton.mpr rfl) ty hty
          · change some (r.clock l now) = some ty at hty; injection hty with hty; exact hty.symm
        have hnow2 : eff.val = r.latest (l ++ [.normal ev_comp, evH]) := by
          rw [show l ++ [.normal ev_comp, evH] = (l ++ [.normal ev_comp]) ++ [evH] by simp,
              IpLayerTop.latest_append, latest_singleton_some _ _ (r.clock l now) rfl, ← hnow_comp, heff_val, hclk_eq, Nat.max_self]
        obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeEvolved_close_le
          (s' := { s with host := { s.host with now := eff }, reasm := r' }) (st' := { st with q := qRel })
          hrun0 hsound0 hcfgBase haddrs4 hroutes4 hroutes6
          hrun2 hinv_t hd.reasm6Inv hkept2 (by change r.latest _ ≤ eff.val; rw [hnow2]) hAt2
          (Or.inr (by change eff.val = r.clock l now; rw [heff_val, hclk_eq]))
        exact ⟨{ s with host := { s.host with now := eff }, reasm := r' }, es', hrun_rel, ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩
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
              exact kept_native_evolved_append hrunInit2 hkept_up
                (by simp [ipEvolvedBelow, evE, tookBelow, Whole.whole, Machines.Rfc.ofSteps])
                (by simp [ipEvolvedAbove, evE, tookAbove, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps])
                (by simp [ipEvolvedUp, evE, ups, Whole.whole, Machines.Rfc.ofSteps])
                (by simp [ipEvolvedDown, evE, downs, Whole.whole, Machines.Rfc.ofSteps])
            have hAt2 : r.At (r.clock l now) [.normal ev_comp, evE] := by
              intro y hy ty hty; simp at hy; rcases hy with rfl | rfl
              · exact hAt_comp _ (List.mem_singleton.mpr rfl) ty hty
              · cases hty
            have hnow2 : s.host.now.val = r.latest (l ++ [.normal ev_comp, evE]) := by
              rw [show l ++ [.normal ev_comp, evE] = (l ++ [.normal ev_comp]) ++ [evE] by simp,
                  IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero, ← hnow_comp]
            obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeEvolved_close_le
              (s' := { s with reasm := r' }) (st' := { st with q := qRel })
              hrun0 hsound0 hcfgBase haddrs4 hroutes4 hroutes6
              hrun2 hinv_rel hd.reasm6Inv hkept2 (by rw [← hnow2]) hAt2 (Or.inr hclk_eq.symm)
            exact ⟨none, ip_held_refused_error_low s pr e, { s with reasm := r' }, es', hrel_sn,
              by rw [hu] at atSt'; exact ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩
          | Transport pr dg =>
            obtain ⟨s'', es', hrel_p, hrel', hAt', hOn'⟩ := href_trans pr dg .Protocol (.Neither (.Upward (.Transport pr dg))) hu
              (by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
            exact ⟨some .Protocol, ip_held_refused_proto_low s pr dg, s'', es', hrel_p,
              by rw [hu] at hrel'; exact hrel', hAt', hOn'⟩
      · obtain ⟨s'', es', hrel_p, hrel', hAt', hOn'⟩ := href_trans pr dg .Port (.Refused ⟨dg⟩) hu_eq
          (by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
        exact ⟨some .Port, ip_held_refused_port_low s dg, s'', es', hrel_p, hrel', hAt', hOn'⟩

end NativeArrivalLowMtuV6Held

#print axioms ipNativeEvolvedRel_heldThen_v6_of_lt_1280

end StackGlue.Poll
