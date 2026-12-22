import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Arrive
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Held
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtu

/-! Complete low-MTU (`68..575`) and full-range (`68..65535`) native IPv6
packet arrival directly on `IpNativeEvolvedAt` against `ipNativeEvolvedRfc`:
- `ipNativeEvolvedAt_arrive_v6_of_lt_576` covers every IPv6 packet across
  `68..575` under `IpEvolvedArriveReady` without any extra clock premise;
- `ipNativeEvolvedAt_arrive_v6_multicast_of_lt_576` discharges
  `IpNativeLowMtuPacketObligation.v6MulticastAccepted` verbatim;
- `ipNativeEvolvedRel_arrive_v6_full_range` unifies `68..575` and `576..65535`
  into complete unconditional IPv6 packet arrival across the entire `68..65535`
  native device MTU range. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section NativeArrivalLowMtuV6Top

variable {R MB : Usize}

private theorem latest_le_of_at {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {t : Nat} :
    ∀ {xs : List IpEvolvedEv}, (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At t xs →
      (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest xs ≤ t
  | [], _ => Nat.zero_le _
  | e :: rest, hat => by
    have hih := latest_le_of_at (fun x hx => hat x (List.mem_cons_of_mem _ hx))
    change max (((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).time e).getD 0)
      ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest rest) ≤ t
    cases ht : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).time e with
    | none => simpa using hih
    | some tv =>
      have := hat e List.mem_cons_self tv ht
      simp [this, hih]

/-- If appending one own, in-clock event `evD` to `es` is `OnTime` for
`ipNativeEvolvedRfc`, then `es` itself is `OnTime`. -/
theorem ipNativeEvolved_onTime_of_own_drop
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {l0 es : List IpEvolvedEv} {evD : IpEvolvedEv} {t : Nat}
    (hOwn : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).Own evD)
    (hAtD : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At t [evD])
    (hOn : Machines.Calls.OnTime (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) l0 (es ++ [evD]) t t) :
    Machines.Calls.OnTime (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) l0 es t t := by
  intro hrec
  obtain ⟨ext, hown, hfrom, hfin⟩ := hOn hrec
  refine ⟨evD :: ext, ?_, ?_, ?_⟩
  · intro e he; rcases List.mem_cons.mp he with rfl | he'; exact hOwn; exact hown e he'
  · intro e he te hte
    rcases List.mem_cons.mp he with rfl | he'
    · rw [hAtD e (List.mem_singleton.mpr rfl) te hte]
    · exact hfrom e he' te hte
  · simpa [List.append_assoc] using hfin

/-- Exact low-MTU (`68..575`) native IPv6 packet arrival on `IpNativeEvolvedAt`
under `IpEvolvedArriveReady`, covering both unaddressed drops and multicast-
accepted delivery/ICMPv6/fragmentation/reassembly/held/refusal paths without
any extra clock premise. -/
theorem ipNativeEvolvedAt_arrive_v6_of_lt_576
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (mc : Bool)
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hlt : c₀.mtu.val < 576)
    (ready : IpEvolvedArriveReady c e4 r4 r6 s st now) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)) := by
  let mem := ipMem R MB
  set r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
  set m := ipTakes R MB
  set t := r.clock l now
  have hclk : t = max (min now.val (U64.max - 1)) s.host.now.val := by
    simp only [t, Machines.Rfc.clock, Machines.callTime, r, atSt.now_eq]
  have ht_lt : t < U64.max := by rw [hclk]; have := atSt.inv.nowBelowMax; omega
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have hltC : c.mtu.val < 576 := by rw [hMtu]; exact hlt
  let lc : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
  have hcast6 : cast6 mc = ok lc := by unfold cast6; dsimp only [lc]; cases mc <;> rfl
  have hlc_ne : (IpLayerV4.castOf lc != .unicast) = mc := by dsimp only [lc]; cases mc <;> simp [IpLayerV4.castOf, bne]
  have hrun0 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ l st := atSt.runsInit
  have hsound0 : ∀ k r0, (k, r0) ∈ st.q.reasm → (¬ ∃ n z, Finished r0 n z) → IpLayerRuns.Sound r0 :=
    fun k r0 hm _ => atSt.inv.sound k r0 hm
  obtain ⟨h0, hset_branch, hinv0, ht0, hleft0, hs0_sync⟩ :
      ∃ h0,
        (if s.host.routes6_len != 0#usize then Host.set_now mem s.host (callNow now) else ok s.host) = ok h0 ∧
        IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 { s with host := h0 } st.q ∧
        t = max (callNow now).val h0.now.val ∧
        (LeftOwed mem h0 (callNow now) → LeftOwed mem s.host (callNow now)) ∧
        (({ s with host := h0 } = s ∧ h0.now = s.host.now) ∨ h0.now.val = t) := by
    have hr6_len : r6.length = s.host.routes6_len.val := by
      rw [← atSt.inv.routes6Take]; unfold liveRoutes6
      rw [List.length_take, s.host.routes6.property]; exact Nat.min_eq_left atSt.inv.routes6Len
    by_cases hr6 : r6 = []
    · have hr6z : (s.host.routes6_len != 0#usize) = false := by
        have hv : s.host.routes6_len.val = 0 := by rw [← hr6_len, hr6]; rfl
        have : s.host.routes6_len = 0#usize := UScalar.eq_of_val_eq hv; simp [this]
      exact ⟨s.host, by simp [hr6z], atSt.inv, by rw [hclk, callNow_val], id, Or.inl ⟨rfl, rfl⟩⟩
    · have hr6nz : (s.host.routes6_len != 0#usize) = true := by
        have hpos : 0 < r6.length := List.length_pos_iff.mpr hr6
        have hne : s.host.routes6_len ≠ 0#usize := fun hz => by rw [hz] at hr6_len; change r6.length = 0 at hr6_len; omega
        simpa using hne
      have hcn_lt : (callNow now).val < U64.max := by rw [callNow_val]; omega
      have hcn_id : callNow (callNow now) = callNow now := UScalar.eq_of_val_eq (by rw [callNow_val]; omega)
      obtain ⟨h0, hset_ok, h0_now, _, _, hinv0⟩ := atSt.inv.with_set_now_later (callNow now)
      have h0_val : h0.now.val = t := by rw [h0_now, hcn_id, hclk, callNow_val]
      exact ⟨h0, by simp only [hr6nz, ↓reduceIte]; exact hset_ok, hinv0, by rw [h0_val, hclk, callNow_val]; omega,
        fun hlo => native_leftOwed_of_set_now hset_ok hcn_lt hlo, Or.inr h0_val⟩
  have hunf : ∀ e ∈ st.q.reasm, ¬ ∃ n z, Finished e.2 n z := fun e he ⟨n, z, hf⟩ => by
    have := (ipNativeEvolvedRuns_specInv atSt.runsInit).2 e.1 e.2 n z he hf
    rw [atSt.inv.heldNone] at this; simp at this
  let s0 := { s with host := h0 }
  obtain ⟨a, s', harr6, _, hbody6⟩ := v6_arrive_native_of_lt_576 s0 st.q hinv0 hltC atSt.v6_entries hunf
    hinv0.owed.count_pos (callNow now) t ht0 ht_lt lc p
  have harr : m.arrive s now (.Packet (.Ipv6 p mc)) = ok (a, s') := by
    change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      mem s now (.Packet (.Ipv6 p mc)) = ok (a, s')
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    simp only [call_time_eq, hset_branch, hcast6, Std.bind_ok, bind_ok]; exact harr6
  refine ⟨a, s', harr, by cases a <;> trivial, ?_⟩
  rcases hbody6 with ⟨rfl, hs'_eq0, hfits, hctrl6⟩ |
      ⟨s1, q0, pre, hpre, hinv1, hinv6_1, ev, q', hnr, hstep, hbel, habv, hdwn, htm, hres⟩
  · -- Branch 1: `LeftOwed` control-only bailout
    right
    have hkeptOff : Kept r RfcFormIpReading.ipReading (l ++ []) (h ++ [.offered (.Packet (.Ipv6 p mc))]) := by
      rw [List.append_nil]
      exact ⟨atSt.kept.1,
        by simpa [tookBelow_append, tookBelow] using atSt.kept.below,
        by simpa [tookAbove_append, tookAbove] using atSt.kept.above,
        by simpa [ups, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, Machines.Calls.Ev.asUp] using atSt.kept.up,
        by simpa [downs, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, Machines.Calls.Ev.asDown] using atSt.kept.down⟩
    have hnow_le : r.latest (l ++ []) ≤ s0.host.now.val := by
      rw [List.append_nil, ← atSt.now_eq]; rcases hs0_sync with ⟨_, hnw⟩ | hnw
      · change s.host.now.val ≤ h0.now.val; rw [hnw]
      · change s.host.now.val ≤ h0.now.val; rw [hnw, hclk]; exact Nat.le_max_right _ _
    have hsync0 : (st.q.aged = s0.host.now.val ∧ s0.host.now.val = r.latest (l ++ [])) ∨ s0.host.now.val = t := by
      rcases hs0_sync with ⟨_, hnw⟩ | hnw
      · left; exact ⟨by change st.q.aged = h0.now.val; rw [hnw, atSt.aged],
          by change h0.now.val = _; rw [List.append_nil, hnw, atSt.now_eq]⟩
      · exact Or.inr hnw
    obtain ⟨es', st'', atSt', hAt', hOn', groups4, groups6⟩ := ipNativeEvolved_close_le (s' := s0) (places := by rw [← hs'_eq0]; ip_places) (st' := st)
      hrun0 hsound0 atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq
      (by simpa using atSt.runs) hinv0 atSt.v6_entries hkeptOff hnow_le (fun _ hx => by cases hx) hsync0
    exact ⟨rfl,
      ipNativeEvolvedInv_owes_of_leftOwed_of_lt_1280 (plain4 := ready.plain4) atSt.inv (by omega) now (hleft0 hfits),
      es', controlOnly_of_nativeEvolvedAt atSt' (by rw [groups4, groups6]; exact hctrl6), by rw [hs'_eq0]; exact ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩
  · -- Branch 2: Normal arrival (`pre` + `.normal ev` + optional `AgedRun6`/`SilentStep6Native`, `Up`, or `Held`)
    left
    let st0 : IpEvolvedState := { st with q := q0 }
    have hHost0 : st0.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
      unfold IpEvolvedState.hostConfig IpEvolvedState.hosts; rw [atSt.addrs4Eq]; exact hostsOfConfig_now atSt.cfgBase hinv1.six (hinv1.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 atSt.cfgBase))) hinv1.loopback hinv1.timeout4
    have hpre_facts : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀) (l ++ pre) st0 ∧
        Kept r RfcFormIpReading.ipReading (l ++ pre) h ∧ r.At t pre ∧
        r.latest (l ++ pre) ≤ s1.host.now.val ∧
        ((q0.aged = s1.host.now.val ∧ s1.host.now.val = r.latest (l ++ pre)) ∨ s1.host.now.val = t) := by
      rcases hpre with (⟨rfl, hs1_eq0, rfl⟩ | ⟨k_e, rfl, hst_e, hnow_e⟩) | ⟨preW, rfl, hsp⟩
      · refine ⟨by simpa using atSt.runs, by simpa using atSt.kept, (fun _ hx => by cases hx), ?_, ?_⟩
        · rw [List.append_nil, ← atSt.now_eq, hs1_eq0]; rcases hs0_sync with ⟨_, hnw⟩ | hnw
          · change s.host.now.val ≤ h0.now.val; rw [hnw]
          · change s.host.now.val ≤ h0.now.val; rw [hnw, hclk]; exact Nat.le_max_right _ _
        · rw [hs1_eq0]; rcases hs0_sync with ⟨_, hnw⟩ | hnw
          · left; exact ⟨by change st.q.aged = h0.now.val; rw [hnw, atSt.aged],
              by change h0.now.val = _; rw [List.append_nil, hnw, atSt.now_eq]⟩
          · exact Or.inr hnw
      · let evP : IpEvolvedEv := .normal (.expireReasm6 t k_e none)
        have hrunP : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀) (l ++ [evP]) st0 :=
          atSt.snoc_normal hst_e (by intro hr; cases hr)
        have hrunInitP : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [evP]) st0 :=
          runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrunP
        have hkeptP : Kept r RfcFormIpReading.ipReading (l ++ [evP]) h := by
          simpa using kept_native_evolved_append (xs := []) hrunInitP atSt.kept rfl rfl .nil .nil
        have hAtP : r.At t [evP] := by
          intro x hx tx htx; have hxe := List.mem_singleton.mp hx; rw [hxe] at htx
          change some t = some tx at htx; injection htx with htx; exact htx.symm
        have hlatP : r.latest (l ++ [evP]) ≤ s1.host.now.val := by
          rw [hnow_e, IpLayerTop.latest_append, latest_singleton_some _ _ t rfl, ← atSt.now_eq, hclk]; omega
        exact ⟨hrunP, hkeptP, hAtP, hlatP, Or.inr hnow_e⟩
      · have hrunP : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀) (l ++ preW.map .normal) st0 :=
          ipNativeEvolved_runs_append atSt.runs (runs_normal_of_whole_native atSt.hostConfig_eq hsp.no_reconfig
            (fun e he => Whole.not_setsHost_of_above_nil (List.flatMap_eq_nil_iff.mp hsp.above_nil e he)) hsp.runs)
        have hrunInitP : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ preW.map .normal) st0 :=
          runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrunP
        have hB : (preW.map IpEvolvedEv.normal).flatMap (ipEvolvedBelow c₀) = [] := by
          rw [List.flatMap_map]
          have : preW.flatMap (fun ew => ipEvolvedBelow c₀ (.normal ew)) =
              preW.flatMap (Whole.whole (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ipChoices).below :=
            List.flatMap_congr fun ew _ => ipEvolvedBelow_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ew _ (Or.inl rfl)
          rw [this]; exact hsp.below_nil
        have hA : (preW.map IpEvolvedEv.normal).flatMap (ipEvolvedAbove c₀) = [] := by
          rw [List.flatMap_map]
          have : preW.flatMap (fun ew => ipEvolvedAbove c₀ (.normal ew)) =
              preW.flatMap (Whole.whole (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ipChoices).above :=
            List.flatMap_congr fun ew _ => ipEvolvedAbove_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ew _ (Or.inl rfl)
          rw [this]; exact hsp.above_nil
        have hU : (preW.map IpEvolvedEv.normal).flatMap (ipEvolvedUp c₀) = [] := by
          rw [List.flatMap_map]
          have : preW.flatMap (fun ew => ipEvolvedUp c₀ (.normal ew)) =
              preW.flatMap (Whole.whole (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ipChoices).up :=
            List.flatMap_congr fun ew _ => ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ew _ (Or.inl rfl)
          rw [this]; exact hsp.up_nil
        have hD : (preW.map IpEvolvedEv.normal).flatMap (ipEvolvedDown c₀) = [] := by
          rw [List.flatMap_map]
          have : preW.flatMap (fun ew => ipEvolvedDown c₀ (.normal ew)) =
              preW.flatMap (Whole.whole (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ipChoices).down :=
            List.flatMap_congr fun ew _ => ipEvolvedDown_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ew _ (Or.inl rfl)
          rw [this]; exact hsp.down_nil
        have hkeptP : Kept r RfcFormIpReading.ipReading (l ++ preW.map .normal) h := by
          simpa using kept_native_evolved_append (xs := []) hrunInitP atSt.kept
            (by simpa [tookBelow] using hB) (by simpa [tookAbove] using hA) (by simp [ups, hU]) (by simp [downs, hD])
        have hAtP : r.At t (preW.map .normal) := by
          intro x hx tx htx; obtain ⟨ew, hew, rfl⟩ := List.mem_map.mp hx
          change ipEvolvedTime c₀ (.normal ew) = some tx at htx
          rw [ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ew _ (Or.inl rfl)] at htx
          exact hsp.at_t ew hew tx htx
        rcases hsp.clock_move with ⟨rfl, hs1_now⟩ | ⟨_, hs1_t⟩
        · have hq0_eq : q0 = st.q := by
            have hr0 := hsp.runs; generalize hl0 : ([] : List Whole.Ev) = l0 at hr0
            cases hr0 with | nil h => exact h | snoc _ _ => simp at hl0
          have hlatP : r.latest (l ++ [].map .normal) ≤ s1.host.now.val := by
            simp only [List.map_nil, List.append_nil]; rw [← atSt.now_eq, hs1_now]
            rcases hs0_sync with ⟨_, hnw⟩ | hnw
            · change s.host.now.val ≤ h0.now.val; rw [hnw]
            · change s.host.now.val ≤ h0.now.val; rw [hnw, hclk]; exact Nat.le_max_right _ _
          have hsyncP : (q0.aged = s1.host.now.val ∧ s1.host.now.val = r.latest (l ++ [].map .normal)) ∨ s1.host.now.val = t := by
            rw [hq0_eq, hs1_now]; rcases hs0_sync with ⟨_, hnw⟩ | hnw
            · left; exact ⟨by change st.q.aged = h0.now.val; rw [hnw, atSt.aged],
                by change h0.now.val = _; rw [List.map_nil, List.append_nil, hnw, atSt.now_eq]⟩
            · exact Or.inr hnw
          exact ⟨hrunP, hkeptP, hAtP, hlatP, hsyncP⟩
        · have hlatP : r.latest (l ++ preW.map .normal) ≤ s1.host.now.val := by
            rw [hs1_t, IpLayerTop.latest_append]
            exact max_le (by rw [← atSt.now_eq, hclk]; exact Nat.le_max_right _ _) (latest_le_of_at hAtP)
          exact ⟨hrunP, hkeptP, hAtP, hlatP, Or.inr hs1_t⟩
    obtain ⟨hrunP, hkeptP, hAtP, hlatP, hsyncP⟩ := hpre_facts
    let ev1 : IpEvolvedEv := .normal ev
    let st1 : IpEvolvedState := { st0 with q := q' }
    have hstep1 : IpNativeEvolvedStep c₀ st0 ev1 st1 :=
      (IpEvolvedStep.normal (Whole.not_setsHost_of_above_nil habv) q' hnr (by change Whole.Step (st0.hostConfig c₀) ipChoices q0 ev q'; rw [hHost0]; exact hstep))
    have hrun1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀) (l ++ (pre ++ [ev1])) st1 := by
      rw [← List.append_assoc]; exact .snoc hrunP hstep1
    have hrunInit1 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ (pre ++ [ev1])) st1 :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun1
    have hbel1 : ipEvolvedBelow c₀ ev1 = [.input (.ipv6 (wire p.val) mc)] := by
      rw [ipEvolvedBelow_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ (Or.inl rfl), hbel, hlc_ne]
    have habv1 : ipEvolvedAbove c₀ ev1 = [] := by
      rw [ipEvolvedAbove_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ (Or.inl rfl), habv]
    have hdwn1 : ipEvolvedDown c₀ ev1 = [] := by
      rw [ipEvolvedDown_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ (Or.inl rfl), hdwn]
    have hAt1 : r.At t (pre ++ [ev1]) := by
      intro x hx tx htx; rcases List.mem_append.mp hx with hp | h1
      · exact hAtP x hp tx htx
      · rw [List.mem_singleton.mp h1] at htx
        change ipEvolvedTime c₀ ev1 = some tx at htx
        rw [ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ (Or.inl rfl)] at htx
        rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
        · rw [htn] at htx; cases htx
        · rw [hts] at htx; injection htx with htx; exact htx.symm
    have hlat1_le : r.latest (l ++ (pre ++ [ev1])) ≤ s'.host.now.val := by
      rw [← List.append_assoc, IpLayerTop.latest_append]
      rcases htm with ⟨htn, hnw⟩ | ⟨hts, hnw⟩
      · have ht0' : ipEvolvedTime c₀ ev1 = none := by
          rw [ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ (Or.inl rfl)]; exact htn
        rw [latest_singleton_none r ev1 ht0', Nat.max_zero, hnw]; exact hlatP
      · have ht0' : ipEvolvedTime c₀ ev1 = some t := by
          rw [ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ (Or.inl rfl)]; exact hts
        rw [latest_singleton_some r ev1 t ht0', hnw]
        have hs1_le_t : s1.host.now.val ≤ t := by
          rcases hsyncP with ⟨_, h_⟩ | h_
          · rw [h_, IpLayerTop.latest_append]
            exact max_le (by rw [← atSt.now_eq, hclk]; exact Nat.le_max_right _ _) (latest_le_of_at hAtP)
          · exact le_of_eq h_
        exact max_le (le_trans hlatP hs1_le_t) (le_refl _)
    have hHost1 : st1.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
      have h6 : q'.six = q0.six := Whole.step_six hstep
      have same : st1.hosts c₀ = st0.hosts c₀ := by simp only [st1, IpEvolvedState.hosts, h6]; rfl
      change (st1.hosts c₀).now q' = _
      rw [same]; exact (Whole.step_now hstep (Whole.not_setsHost_of_above_nil habv)).trans hHost0
    rcases hres with ⟨rfl, hup_nil, hdone_res⟩ | ⟨u, u', rfl, hup_eq, hru, htr_props, hinv', hinv6'⟩ |
        ⟨rfl, hs'_t, htm_held, hup_nil, ⟨hhd⟩⟩
    · -- Case A: `Arrival.Done`
      have hup1 : ipEvolvedUp c₀ ev1 = [] := by
        rw [ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ (Or.inl rfl), hup_nil]
      have hkept1 : Kept r RfcFormIpReading.ipReading (l ++ (pre ++ [ev1])) (h ++ [.below (.Packet (.Ipv6 p mc))]) := by
        rw [← List.append_assoc] at hrunInit1 ⊢
        exact kept_native_evolved_append hrunInit1 hkeptP
          (by simp [tookBelow, RfcFormIpReading.ipReading, hbel1, ipWire_eq_ev])
          (by simp [tookAbove, habv1]) (by simp [ups, hup1]) (by simp [downs, hdwn1])
      rcases hdone_res with ⟨hinv', hinv6'⟩ | ⟨ag, qa, ev2, q2, hs'_t, hag, hsilent⟩
      · have hsync1 : (q'.aged = s'.host.now.val ∧ s'.host.now.val = r.latest (l ++ (pre ++ [ev1]))) ∨ s'.host.now.val = t := by
          rcases htm with ⟨htn, hnw⟩ | ⟨_, hnw⟩
          · have hqag : q'.aged = q0.aged := (IpLayerRuns.step_aged_at (t := q0.aged) hstep (Or.inl htn)).elim id id
            have ht0' : ipEvolvedTime c₀ ev1 = none := by
              rw [ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ (Or.inl rfl)]; exact htn
            rcases hsyncP with ⟨hqa0, hl0⟩ | hs1t
            · left; refine ⟨by rw [hqag, hqa0, hnw], ?_⟩
              rw [← List.append_assoc, IpLayerTop.latest_append, latest_singleton_none r ev1 ht0', Nat.max_zero, hnw]; exact hl0
            · right; rw [hnw, hs1t]
          · exact Or.inr hnw
        obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeEvolved_close_le (s' := s') (st' := st1)
          hrun0 hsound0 atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq
          hrun1 hinv' hinv6' hkept1 hlat1_le hAt1 hsync1
        exact ⟨es', fun _ => ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn', (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩
      · have hrun_ag : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
            (l ++ (pre ++ [ev1] ++ ag.map .normal)) { st1 with q := qa } := by
          rw [show l ++ (pre ++ [ev1] ++ ag.map .normal) = (l ++ (pre ++ [ev1])) ++ ag.map .normal by simp [List.append_assoc]]
          exact ipNativeEvolved_runs_append hrun1 (runs_normal_of_whole_native hHost1
            (fun e he => Whole.not_reconfig_of_below_nil (H := .fixed (hostOf c e4 e6 st.groups4 st.groups6)) (ch := ipChoices) (hag.silent e he).1 (hag.silent e he).2.1)
            (fun e he => Whole.not_setsHost_of_above_nil (H := .fixed (hostOf c e4 e6 st.groups4 st.groups6)) (ch := ipChoices) (hag.silent e he).2.1)
            hag.runs)
        have hHostA : ({ st1 with q := qa } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
          have h6 : qa.six = q'.six ∧ (st1.hosts c₀).now qa = (st1.hosts c₀).now q' := by
            clear hrun_ag hsilent; have hr := hag.runs
            have hns : ∀ e ∈ ag, ¬ e.SetsHost := fun e he => Whole.not_setsHost_of_above_nil
              (H := .fixed (hostOf c e4 e6 st.groups4 st.groups6)) (ch := ipChoices) (hag.silent e he).2.1
            clear hag
            induction hr with
            | nil h0 => subst h0; exact ⟨rfl, rfl⟩
            | @snoc _ _ _ e' _ hst ih =>
              obtain ⟨six, now⟩ := ih (fun ev hm => hns ev (List.mem_append_left _ hm))
              exact ⟨(Whole.step_six hst).trans six, (Whole.step_now hst
                (hns e' (List.mem_append_right _ (List.mem_singleton_self _)))).trans now⟩
          have same : ({ st1 with q := qa } : IpEvolvedState).hosts c₀ = st1.hosts c₀ := by
            simp only [st1, IpEvolvedState.hosts, h6.1]
          change (({ st1 with q := qa } : IpEvolvedState).hosts c₀).now qa = _
          rw [same]; exact h6.2.trans hHost1
        let ev2' : IpEvolvedEv := .normal ev2
        let st2 : IpEvolvedState := { st1 with q := q2 }
        have hrun2 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
            (l ++ (pre ++ [ev1] ++ ag.map .normal ++ [ev2'])) st2 := by
          rw [show l ++ (pre ++ [ev1] ++ ag.map .normal ++ [ev2']) = (l ++ (pre ++ [ev1] ++ ag.map .normal)) ++ [ev2'] by simp [List.append_assoc]]
          exact .snoc hrun_ag (IpEvolvedStep.normal (Whole.not_setsHost_of_above_nil hsilent.above) q2 hsilent.not_reconfig
            (by change Whole.Step (({ st1 with q := qa } : IpEvolvedState).hostConfig c₀) ipChoices qa ev2 q2; rw [hHostA]; exact hsilent.step))
        have hrunInit2 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ (pre ++ [ev1] ++ ag.map .normal ++ [ev2'])) st2 :=
          runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun2
        have hag_sil : ∀ {α : Type} (f : Whole.Ev → List α), (∀ e ∈ ag, f e = []) → ag.flatMap f = [] :=
          fun _ hf => List.flatMap_eq_nil_iff.mpr hf
        have hsil_B : (ag.map IpEvolvedEv.normal ++ [ev2']).flatMap (ipEvolvedBelow c₀) = [] := by
          simp only [List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
          rw [hag_sil _ (fun e he => by rw [ipEvolvedBelow_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) e _ (Or.inl rfl)]; exact (hag.silent e he).1),
            ipEvolvedBelow_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ (Or.inl rfl), hsilent.below]; rfl
        have hsil_A : (ag.map IpEvolvedEv.normal ++ [ev2']).flatMap (ipEvolvedAbove c₀) = [] := by
          simp only [List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
          rw [hag_sil _ (fun e he => by rw [ipEvolvedAbove_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) e _ (Or.inl rfl)]; exact (hag.silent e he).2.1),
            ipEvolvedAbove_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ (Or.inl rfl), hsilent.above]; rfl
        have hsil_U : (ag.map IpEvolvedEv.normal ++ [ev2']).flatMap (ipEvolvedUp c₀) = [] := by
          simp only [List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
          rw [hag_sil _ (fun e he => by rw [ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) e _ (Or.inl rfl)]; exact (hag.silent e he).2.2.1),
            ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ (Or.inl rfl), hsilent.up]; rfl
        have hsil_D : (ag.map IpEvolvedEv.normal ++ [ev2']).flatMap (ipEvolvedDown c₀) = [] := by
          simp only [List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
          rw [hag_sil _ (fun e he => by rw [ipEvolvedDown_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) e _ (Or.inl rfl)]; exact (hag.silent e he).2.2.2.1),
            ipEvolvedDown_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ (Or.inl rfl), hsilent.down]; rfl
        have hkept2 : Kept r RfcFormIpReading.ipReading (l ++ (pre ++ [ev1] ++ ag.map .normal ++ [ev2']))
            (h ++ [.below (.Packet (.Ipv6 p mc))]) := by
          have hassoc : l ++ (pre ++ [ev1] ++ ag.map .normal ++ [ev2']) =
              (l ++ (pre ++ [ev1])) ++ (ag.map .normal ++ [ev2']) := by simp [List.append_assoc]
          rw [hassoc] at hrunInit2 ⊢
          simpa using kept_native_evolved_append (xs := []) hrunInit2 hkept1
            (by simpa [tookBelow] using hsil_B) (by simpa [tookAbove] using hsil_A)
            (by simp [ups, hsil_U]) (by simp [downs, hsil_D])
        have hAt2 : r.At t (pre ++ [ev1] ++ ag.map .normal ++ [ev2']) := by
          intro x hx tx htx
          rcases List.mem_append.mp hx with h12 | h2
          · rcases List.mem_append.mp h12 with h1 | ha
            · exact hAt1 x h1 tx htx
            · obtain ⟨ew, hew, rfl⟩ := List.mem_map.mp ha
              change ipEvolvedTime c₀ (.normal ew) = some tx at htx
              rw [ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ew _ (Or.inl rfl), (hag.silent ew hew).2.2.2.2] at htx
              injection htx with htx; exact htx.symm
          · rw [List.mem_singleton.mp h2] at htx
            change ipEvolvedTime c₀ ev2' = some tx at htx
            rw [ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ (Or.inl rfl)] at htx
            rcases hsilent.time with htn | hts
            · rw [htn] at htx; cases htx
            · rw [hts] at htx; injection htx with htx; exact htx.symm
        have hlat2_le : r.latest (l ++ (pre ++ [ev1] ++ ag.map .normal ++ [ev2'])) ≤ s'.host.now.val := by
          rw [hs'_t, IpLayerTop.latest_append]
          exact max_le (by rw [← atSt.now_eq, hclk]; exact Nat.le_max_right _ _) (latest_le_of_at hAt2)
        obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeEvolved_close_le (s' := s') (st' := st2)
          hrun0 hsound0 atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq
          hrun2 hsilent.inv hsilent.table hkept2 hlat2_le hAt2 (Or.inr hs'_t)
        exact ⟨es', fun _ => ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn', (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩
    · -- Case B: `Arrival.Up u` (with `refused` via `ipNativeEvolvedRel_refused_v6_of_lt_1280`)
      have hup1 : ipEvolvedUp c₀ ev1 = [u'] := by
        rw [ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ (Or.inl rfl), hup_eq]
      have hkept1 : Kept r RfcFormIpReading.ipReading (l ++ (pre ++ [ev1]))
          (h ++ .below (.Packet (.Ipv6 p mc)) :: Machines.Calls.answer (.Up u)) := by
        rw [← List.append_assoc] at hrunInit1 ⊢
        exact kept_native_evolved_append hrunInit1 hkeptP
          (by simp [hbel1, tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, ipWire_eq_ev])
          (by simp [habv1, tookAbove, Machines.Calls.answer])
          (by simp [hup1, ups, Machines.Calls.answer, List.filterMap, Machines.Calls.Ev.asUp]; exact readUp6_to_reading u u' hru)
          (by simp [hdwn1, downs, Machines.Calls.answer])
      have hsync1 : (q'.aged = s'.host.now.val ∧ s'.host.now.val = r.latest (l ++ (pre ++ [ev1]))) ∨ s'.host.now.val = t := by
        rcases htm with ⟨htn, hnw⟩ | ⟨_, hnw⟩
        · have hqag : q'.aged = q0.aged := (IpLayerRuns.step_aged_at (t := q0.aged) hstep (Or.inl htn)).elim id id
          have ht0' : ipEvolvedTime c₀ ev1 = none := by
            rw [ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ (Or.inl rfl)]; exact htn
          rcases hsyncP with ⟨hqa0, hl0⟩ | hs1t
          · left; refine ⟨by rw [hqag, hqa0, hnw], ?_⟩
            rw [← List.append_assoc, IpLayerTop.latest_append, latest_singleton_none r ev1 ht0', Nat.max_zero, hnw]; exact hl0
          · right; rw [hnw, hs1t]
        · exact Or.inr hnw
      obtain ⟨es', st'', atSt', hAt', hOn', hG4, hG6⟩ := ipNativeEvolved_close_le (s' := s') (st' := st1)
        hrun0 hsound0 atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq
        hrun1 hinv' hinv6' hkept1 hlat1_le hAt1 hsync1
      refine ⟨es', fun _ => ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn', (fun h0 => by cases h0), fun u0 hu0 why hbu => ?_⟩
      injection hu0 with hu0; subst hu0
      have hdg : ∀ pr dg, u = .Upward (.Transport pr dg) →
          40 ≤ dg.packet.length ∧ byteAt (wire dg.packet.val) 0 / 16 = 6 ∧
          ∃ pr0 pos0, Accepted6 (hostOf c e4 e6 st''.groups4 st''.groups6) (wire dg.packet.val) pr0 pos0 := fun pr dg hu_eq => by
        obtain ⟨h40d, hv6d, ⟨pos0, hacc0⟩, _⟩ := htr_props pr dg hu_eq
        exact ⟨h40d, hv6d, pr.val, pos0, by rw [hG4, hG6]; exact hacc0⟩
      have hupw : ∃ up, u = .Upward up := by
        cases hu_c : u with
        | Upward up => exact ⟨up, rfl⟩
        | ProbeDue _ _ => rw [hu_c] at hru; exact False.elim hru
      exact ipNativeEvolvedRel_refused_v6_of_lt_1280 now u atSt' (by omega) hdg hupw why hbu
    · -- Case C: `Arrival.Held` (with `HeldThen` via `ipNativeEvolvedRel_heldThen_v6_of_lt_1280`)
      have hup1 : ipEvolvedUp c₀ ev1 = [] := by
        rw [ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ (Or.inl rfl), hup_nil]
      have hkept1 : Kept r RfcFormIpReading.ipReading (l ++ (pre ++ [ev1])) (h ++ [.below (.Packet (.Ipv6 p mc))]) := by
        rw [← List.append_assoc] at hrunInit1 ⊢
        exact kept_native_evolved_append hrunInit1 hkeptP
          (by simp [tookBelow, RfcFormIpReading.ipReading, hbel1, ipWire_eq_ev])
          (by simp [tookAbove, habv1]) (by simp [ups, hup1]) (by simp [downs, hdwn1])
      have hnow_eq_t : s'.host.now.val = r.latest (l ++ (pre ++ [ev1])) := by
        have ht1_some : ipEvolvedTime c₀ ev1 = some t := by
          rw [ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ (Or.inl rfl)]; exact htm_held
        have hge : t ≤ r.latest (l ++ (pre ++ [ev1])) := by
          rw [← List.append_assoc, IpLayerTop.latest_append, latest_singleton_some r ev1 t ht1_some]
          exact Nat.le_max_right _ _
        omega
      let qRel : Whole.State := { q' with reasm := q'.reasm.filter (fun e => decide (e.1 ≠ hhd.k)), held := none }
      obtain ⟨evC, hstepC, hbelC, habvC, htmC⟩ : ∃ evC : Whole.Ev,
          Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices q' evC qRel ∧
          ipEvolvedBelow c₀ (.normal evC) = [] ∧ ipEvolvedAbove c₀ (.normal evC) = [] ∧
          (ipEvolvedTime c₀ (.normal evC) = none ∨ ipEvolvedTime c₀ (.normal evC) = some t) := by
        rcases hhd.outcome with ⟨pr, rec6, hrecv, hno58, _, _⟩ | ⟨pos, out, pr, x, hacc58, hrecv, _, hans, _⟩
        · exact ⟨.completeReasm6 hhd.k (wire hhd.unit.val) (IpLayerV4.castOf hhd.cast != .unicast) (.transport pr rec6),
            ⟨hhd.r, hhd.n, hhd.z, hhd.body, hhd.code, hhd.memQ, hhd.kV6, hhd.notAbandoned, hhd.notTooLong,
              hhd.finished, hhd.reasmBody, hhd.reasmEcn, hhd.fullEq, hhd.linkEq, hrecv, hno58, by simp [qRel, hhd.heldEq]⟩,
            rfl, rfl, Or.inl rfl⟩
        · exact ⟨.completeReasmIcmp6 t hhd.k (wire hhd.unit.val) (IpLayerV4.castOf hhd.cast != .unicast) out (.toUpperLayer pr x) [],
            ⟨hhd.r, hhd.n, hhd.z, hhd.body, hhd.code, hhd.memQ, hhd.kV6, hhd.notAbandoned, hhd.notTooLong,
              hhd.finished, hhd.reasmBody, hhd.reasmEcn, hhd.fullEq, hhd.linkEq, hrecv, pos,
              q'.paths, q'.sent6Frag, hacc58, hans q' t q'.paths q'.sent6 q'.sent6Frag, by simp [qRel, hhd.heldEq]⟩,
            rfl, rfl, Or.inr rfl⟩
      let evD : IpEvolvedEv := .normal evC
      have hnrC : ¬ evC.Reconfig :=
        Whole.not_reconfig_of_below_nil (H := hostsOfConfig c₀ c₀.gateway4 [] [] [] ⟨[], [], none, none⟩) (ch := ipChoices) hbelC habvC
      have hrunD : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ ((pre ++ [ev1]) ++ [evD])) { st1 with q := qRel } := by
        rw [← List.append_assoc]
        exact .snoc hrunInit1 (IpEvolvedStep.normal (Whole.not_setsHost_of_above_nil habvC) qRel hnrC
          (by change Whole.Step (st1.hostConfig c₀) ipChoices q' evC qRel; rw [hHost1]; exact hstepC))
      obtain ⟨r', hrel_post⟩ := reasm_release_spec mem hhd.rCfg s'.reasm
        (q'.reasm.filter (fun e => decide (e.1 ≠ hhd.k))) hhd.idx hhd.k hhd.heldInv
      have hinvRel := hhd.inv_on_free r' hrel_post.inv hrel_post.count_eq hrel_post.data_max_eq hrel_post.holding_count
      have howedRel : ∀ f ∈ qRel.owed, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0 := fun f hf => by
        rw [← hMtu]; exact hinvRel.owedWire f hf
      have hAtEvD : r.At t [evD] := fun x hx tx htx => by
        have hxe := List.mem_singleton.mp hx; rw [hxe] at htx; change ipEvolvedTime c₀ evD = some tx at htx
        rcases htmC with htn | hts
        · rw [htn] at htx; cases htx
        · rw [hts] at htx; injection htx with htx; exact htx.symm
      have hAtD : r.At t ((pre ++ [ev1]) ++ [evD]) := by
        intro x hx tx htx; rcases List.mem_append.mp hx with hx | hx
        · exact hAt1 x hx tx htx
        · exact hAtEvD x hx tx htx
      have hOn1 : OnTime r l (pre ++ [ev1]) t t :=
        ipNativeEvolved_onTime_of_own_drop (evD := evD) ⟨hbelC, habvC⟩ hAtEvD
          (ipNativeEvolved_onTime_of_runs hrun0 hsound0 hrunD rfl howedRel hAtD)
      refine ⟨pre ++ [ev1], fun hne => absurd rfl hne, hAt1, hOn1, ?_, fun _ h0 => by cases h0⟩
      exact fun _ => ipNativeEvolvedRel_heldThen_v6_of_lt_1280 (st := st1) now (by omega) atSt.cfgBase atSt.addrs4Eq
        atSt.routes4Eq atSt.routes6Eq hrun1 hkept1 hnow_eq_t (by rw [hs'_t, hclk]; exact Nat.le_max_left _ _) hhd

/-- Exact discharge of `IpNativeLowMtuPacketObligation.v6MulticastAccepted` on
`IpNativeEvolvedAt` with no extra clock premise beyond `IpEvolvedArriveReady`. -/
theorem ipNativeEvolvedAt_arrive_v6_multicast_of_lt_576
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (mc : Bool)
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hlt : c₀.mtu.val < 576)
    (ready : IpEvolvedArriveReady c e4 r4 r6 s st now)
    (_hAddr : Addressed6 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val)) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)) :=
  ipNativeEvolvedAt_arrive_v6_of_lt_576 now p mc atSt hlt ready

/-- Complete unconditional native IPv6 packet arrival across the entire
`68..65535` native device MTU range on `IpNativeEvolvedAt` under
`IpEvolvedArriveReady`, combining high-MTU (`576..65535`) and low-MTU
(`68..575`) without any remaining IPv6 obligation. -/
theorem ipNativeEvolvedRel_arrive_v6_full_range
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (mc : Bool)
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (ready : IpEvolvedArriveReady c e4 r4 r6 s st now) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)) := by
  by_cases h576 : 576 ≤ c₀.mtu.val
  · exact ipNativeEvolvedRel_arrive_of_ge_576 now (.Packet (.Ipv6 p mc)) atSt h576 ready trivial
  · exact ipNativeEvolvedAt_arrive_v6_of_lt_576 now p mc atSt (by omega) ready

end NativeArrivalLowMtuV6Top

#print axioms ipNativeEvolved_onTime_of_own_drop
#print axioms ipNativeEvolvedAt_arrive_v6_of_lt_576
#print axioms ipNativeEvolvedAt_arrive_v6_multicast_of_lt_576
#print axioms ipNativeEvolvedRel_arrive_v6_full_range

end StackGlue.Poll
