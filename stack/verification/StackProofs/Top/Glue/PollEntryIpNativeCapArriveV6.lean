import StackProofs.Top.Glue.PollEntryIpNativeCapArriveHeld
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedArriveV6

/-!
High-MTU (`576..65535`) IPv6 packet arrival on `IpNativeCapEvolvedAt` with
empty static routes (`r4 = [] ∧ r6 = []`), from `v6_arrive_evolved` on the state itself.
-/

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

section CapArriveV6

variable {R MB : Usize}

private theorem cap_v6_runs_append
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {l es : List IpEvolvedEv} {st st' : IpEvolvedState}
    (h1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) l st)
    (h2 : Machines.Rfc.Runs (· = st) (IpEvolvedStep c₀) es st') :
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ es) st' := by
  induction h2 with
  | nil h0 => subst h0; simpa using h1
  | snoc _ hstep ih => rw [← List.append_assoc]; exact .snoc ih hstep

/-- Steps by events that set neither the loopback setting nor the reassembly timeout keep both, the
IPv6 state and the IPv4 default gateway. -/
private theorem cap_v6_runs_keep {cfg : HostConfig} {q0 q' : Whole.State} {es : List Whole.Ev}
    (runs : Machines.Rfc.Runs (· = q0) (Whole.Step cfg ipChoices) es q')
    (quiet : ∀ e ∈ es, ¬ e.SetsHost) :
    q'.six = q0.six ∧ q'.loopback = q0.loopback ∧ q'.timeout4 = q0.timeout4 ∧ q'.gateway4 = q0.gateway4 := by
  induction runs with
  | nil same => subst same; exact ⟨rfl, rfl, rfl, rfl⟩
  | @snoc pre qa qb e _ step ih =>
    obtain ⟨six, lb, tm, gw⟩ := ih fun x member => quiet x (List.mem_append_left _ member)
    have sets := quiet e (List.mem_append_right _ List.mem_cons_self)
    have keeps : e.loopbackAfter qa.loopback = qa.loopback ∧ e.timeout4After qa.timeout4 = qa.timeout4 := by
      cases e <;> first | exact ⟨rfl, rfl⟩ | exact absurd trivial sets
    exact ⟨(Whole.step_six step).trans six, (Whole.step_loopback step).trans (keeps.1.trans lb), (Whole.step_timeout4 step).trans (keeps.2.trans tm),
      (Whole.step_gateway4 step).trans gw⟩

/-- A model state with the six, loopback setting, reassembly timeout and IPv4 default gateway of `st.q`
reads the host `st` reads. -/
private theorem cap_v6_hostConfig_keep {c₀ : Config} {st : IpEvolvedState} {q : Whole.State}
    (six : q.six = st.q.six) (lb : q.loopback = st.q.loopback) (tm : q.timeout4 = st.q.timeout4)
    (gw : q.gateway4 = st.q.gateway4) :
    ({ st with q := q } : IpEvolvedState).hostConfig c₀ = st.hostConfig c₀ := by
  simp only [IpEvolvedState.hostConfig, IpEvolvedState.hosts, Whole.Hosts.now, six, lb, tm, gw]

private theorem cap_v6_runs_normal_of_whole
    {c₀ : Config} {g4 : List U32} {g6 : List U128}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {st : IpEvolvedState} {ws : List Whole.Ev} {q' : Whole.State}
    (hhc : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (hnr : ∀ e ∈ ws, ¬ e.Reconfig) (hns : ∀ e ∈ ws, ¬ e.SetsHost)
    (hRuns : Machines.Rfc.Runs (· = st.q)
      (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) ws q') :
    Machines.Rfc.Runs (· = st) (IpEvolvedStep c₀)
      (ws.map .normal) { st with q := q' } := by
  induction hRuns with
  | nil hi => subst hi; exact .nil rfl
  | @snoc pre qa qb e hpre hs ih =>
    have hnr_pre : ∀ x ∈ pre, ¬ x.Reconfig := fun x hx => hnr x (List.mem_append_left _ hx)
    have hns_pre : ∀ x ∈ pre, ¬ x.SetsHost := fun x hx => hns x (List.mem_append_left _ hx)
    have hnr_e : ¬ e.Reconfig := hnr e (List.mem_append_right _ (by simp))
    have hk := cap_v6_runs_keep hpre hns_pre
    rw [List.map_append, List.map_singleton]
    exact (ih hnr_pre hns_pre).snoc (IpEvolvedStep.normal (hns e (List.mem_append_right _ (List.mem_singleton_self _))) qb hnr_e (by
      change Whole.Step (({ st with q := qa } : IpEvolvedState).hostConfig c₀) ipChoices qa e qb
      rw [cap_v6_hostConfig_keep (st := st) hk.1 hk.2.1 hk.2.2.1 hk.2.2.2, hhc]; exact hs))

private theorem cap_v6_kept_append
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {l es : List IpEvolvedEv} {h : List IpEv} {st' : IpEvolvedState}
    (hrun : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) st')
    (hk : Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)
    (hB : es.flatMap (ipEvolvedBelow c₀) = [])
    (hA : es.flatMap (ipEvolvedAbove c₀) = [])
    (hU : es.flatMap (ipEvolvedUp c₀) = [])
    (hD : es.flatMap (ipEvolvedDown c₀) = []) :
    Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ es) h := by
  refine ⟨⟨_, hrun⟩, ?_, ?_, ?_, ?_⟩
  · simpa [ipNativeEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, hB] using hk.below
  · simpa [ipNativeEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, hA] using hk.above
  · simpa [Machines.Rfc.madeUp, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, hU] using hk.up
  · simpa [Machines.Rfc.madeDown, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, hD] using hk.down

private theorem cap_v6_latest_le_of_at
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {l es : List IpEvolvedEv} {t : Nat}
    (hl : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest l ≤ t)
    (hAt : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At t es) :
    (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es) ≤ t := by
  rw [ipNativeEvolvedRfc_eq_evolved] at hl hAt ⊢
  exact ipEvolved_latest_le_of_at hl hAt

private theorem cap_v6_ev_latest_none
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    (ev : IpEvolvedEv) (h : ipEvolvedTime c₀ ev = none) :
    (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest [ev] = 0 := by
  simp [Machines.Rfc.latest, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, h]

private theorem cap_v6_ev_latest_some
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    (ev : IpEvolvedEv) (t : Nat) (h : ipEvolvedTime c₀ ev = some t) :
    (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest [ev] = t := by
  simp [Machines.Rfc.latest, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, h]

/-- High-MTU (`576..65535`) empty-route IPv6 packet arrival on `IpNativeCapEvolvedAt`. -/
theorem ipNativeCapEvolvedAt_arrive_v6_empty_of_ge_576
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (mc : Bool)
    (h576 : 576 ≤ c₀.mtu.val)
    (atSt : IpNativeCapEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 [] [] s l h st) :
    IpNativeCapEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)) := by
  let mem := ipMem R MB
  set r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
  set m := ipTakes R MB
  set t := r.clock l now
  have h576c : 576 ≤ c.mtu.val := by rw [atSt.cfgBase]; exact h576
  have hclk : t = max (min now.val (U64.max - 1)) s.host.now.val := by
    simp only [t, Machines.Rfc.clock, Machines.callTime, r, atSt.now_eq]
  have ht : t = max (callNow now).val s.host.now.val := by rw [hclk, callNow_val]
  have ht_lt : t < U64.max := by
    have hNowMax : s.host.now.val < U64.max := atSt.inv.toNativeInv.nowBelowMax
    rw [hclk]; omega
  have hmtu0 : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have hunf := atSt.unfinished
  have hInv : IpEvolvedInv c e4 e6 [] [] st.groups4 st.groups6 s st.q :=
    atSt.inv.toNativeInv.toEvolved (Or.inl h576c)
  let lc : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
  have hcast6 : cast6 mc = ok lc := by unfold cast6; dsimp only [lc]; cases mc <;> rfl
  have hlc_ne : (IpLayerV4.castOf lc != .unicast) = mc := by dsimp only [lc]; cases mc <;> simp [IpLayerV4.castOf, bne]
  have hr6z : (s.host.routes6_len != 0#usize) = false := by
    have hlen : ([] : List routes.Route6).length = s.host.routes6_len.val := by
      rw [← hInv.routes6Take]; unfold liveRoutes6
      rw [List.length_take, s.host.routes6.property]; exact Nat.min_eq_left hInv.routes6Len
    have hv : s.host.routes6_len = 0#usize := UScalar.eq_of_val_eq hlen.symm
    simp [hv]
  obtain ⟨a, s', harr6, _, hbody6⟩ := v6_arrive_evolved s st atSt.hostConfig_eq atSt.routes4Eq
    atSt.routes6Eq hInv atSt.v6_entries hunf (Or.inl rfl) (routes4NoBcastTie_nil e4) (Or.inr rfl) hInv.owed.count_pos
    (Or.inr rfl) (callNow now) t ht ht_lt lc p
  have harr : m.arrive s now (.Packet (.Ipv6 p mc)) = ok (a, s') := by
    change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      mem s now (.Packet (.Ipv6 p mc)) = ok (a, s')
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    simp only [call_time_eq, hr6z, Bool.false_eq_true, ↓reduceIte, hcast6, Std.bind_ok, bind_ok]
    exact harr6
  refine ⟨a, s', harr, by cases a <;> trivial, ?_⟩
  rcases hbody6 with ⟨rfl, hs'_eq, hfits, hctrl6⟩ |
      ⟨s1, q0, pre, hpre, hinv1, hinv6_1, ev, sg6, q', hnr, hrt, htm_rt, hstep, hbel, habv, hdwn, htm, hres⟩
  · -- Branch 1: `LeftOwed` control-only bailout
    right
    have hkeptOff : Kept r RfcFormIpReading.ipReading (l ++ []) (h ++ [.offered (.Packet (.Ipv6 p mc))]) := by
      simpa using cap_kept_pending_below (.Packet (.Ipv6 p mc)) atSt.kept
    have hnow_le : r.latest (l ++ []) ≤ s.host.now.val := by rw [List.append_nil, ← atSt.now_eq]
    obtain ⟨es', st'', atSt', hAt', hOn', groups4, groups6⟩ := ipNativeCap_close_le (s' := s) (st' := st)
      atSt.runsInit (fun k r0 hm _ => atSt.inv.toNativeInv.sound k r0 hm)
      atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq
      (by simpa using atSt.runs) atSt.inv atSt.v6_entries hkeptOff hnow_le (fun _ hx => by cases hx)
      (Or.inl ⟨atSt.aged, by simpa using atSt.now_eq⟩)
    exact ⟨rfl,
      (ip_owes_of_fits_evolved (plain4 := (.inr rfl)) hInv atSt.v6_entries hunf hmtu0
        (Or.inl rfl) (routes4NoBcastTie_nil e4) now hfits),
      es', controlOnly_of_capAt atSt' (by rw [groups4, groups6]; exact hctrl6),
      by rw [hs'_eq]; exact ⟨c, e4, e6, [], [], st'', atSt'⟩, hAt', hOn'⟩
  · -- Branch 2: Normal arrival
    left
    let st0 : IpEvolvedState := { st with q := q0 }
    have hpre_facts : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ pre) st0 ∧
        Kept r RfcFormIpReading.ipReading (l ++ pre) h ∧ r.At t pre ∧
        r.latest (l ++ pre) ≤ s1.host.now.val ∧
        ((q0.aged = s1.host.now.val ∧ s1.host.now.val = r.latest (l ++ pre)) ∨ s1.host.now.val = t) ∧
        q0.six = st.q.six := by
      rcases hpre with ⟨_, _, ends⟩ | ⟨_, preW, rfl, hsp⟩
      · replace ends := ends.run
        have hrunsN := ends.runs
        have hq0_6 : q0.six = st.q.six := (ipNativeEvolvedRuns_lift_six (realSix := st.q.six)
          (fun e member => IpEvolvedEv.preservesSix_of_time_some (ends.quiet e member).2.2.2.2) rfl rfl hrunsN).1
        have hrunP : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ pre) st0 :=
          runs_then atSt.runs hrunsN
        obtain ⟨hkeptP, hAtP, hlatP⟩ := SilentRun.log (r := r) ends rfl rfl rfl rfl rfl
          ⟨_, runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrunP⟩
          atSt.kept (by rw [← atSt.now_eq, hclk]; exact Nat.le_max_right _ _)
        refine ⟨hrunP, hkeptP, hAtP, ?_, ?_, hq0_6⟩ <;> by_cases none_ : pre = []
        · rw [(ends.none_ended none_).1, none_, List.append_nil]; exact atSt.now_eq.ge
        · rw [ends.now_eq none_, hlatP none_]
        · rw [(ends.none_ended none_).1, (ends.none_ended none_).2, none_, List.append_nil]
          exact .inl ⟨atSt.aged, atSt.now_eq⟩
        · exact .inr (ends.now_eq none_)
      · have hrunP : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ preW.map .normal) st0 :=
          cap_v6_runs_append atSt.runs (cap_v6_runs_normal_of_whole atSt.hostConfig_eq hsp.no_reconfig
            (fun e he => Whole.not_setsHost_of_above_nil (List.flatMap_eq_nil_iff.mp hsp.above_nil e he)) hsp.runs)
        have hrunInitP : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ preW.map .normal) st0 :=
          runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrunP
        have hq0_6 : q0.six = st.q.six := (cap_v6_runs_keep hsp.runs
          (fun e he => Whole.not_setsHost_of_above_nil (List.flatMap_eq_nil_iff.mp hsp.above_nil e he))).1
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
        have hkeptP := cap_v6_kept_append hrunInitP atSt.kept hB hA hU hD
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
          have hsyncP : (q0.aged = s1.host.now.val ∧ s1.host.now.val = r.latest (l ++ [].map .normal)) ∨ s1.host.now.val = t :=
            Or.inl ⟨by rw [hq0_eq, hs1_now]; exact atSt.aged,
              by simp only [List.map_nil, List.append_nil]; rw [hs1_now]; exact atSt.now_eq⟩
          exact ⟨hrunP, hkeptP, hAtP, hlatP, hsyncP, hq0_6⟩
        · have hlatP : r.latest (l ++ preW.map .normal) ≤ s1.host.now.val := by
            rw [hs1_t]; exact cap_v6_latest_le_of_at (by rw [← atSt.now_eq, hclk]; exact Nat.le_max_right _ _) hAtP
          exact ⟨hrunP, hkeptP, hAtP, hlatP, Or.inr hs1_t, hq0_6⟩
    obtain ⟨hrunPre, hkeptPre, hAtPre, hlatPre_le, hsyncPre, hq0_6⟩ := hpre_facts
    have hlb0 : q0.loopback = st.q.loopback := hinv1.loopback.trans atSt.inv.toNativeInv.loopback.symm
    have hto0 : q0.timeout4 = st.q.timeout4 := hinv1.timeout4.trans atSt.inv.toNativeInv.timeout4.symm
    have hgw0 : q0.gateway4 = st.q.gateway4 := hinv1.gateway4.trans atSt.inv.toNativeInv.gateway4.symm
    have hhc0 : st0.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 :=
      (cap_v6_hostConfig_keep (st := st) (q := st0.q) hq0_6 hlb0 hto0 hgw0).trans atSt.hostConfig_eq
    have hsg6None : sg6 = none := by
      cases hsg : sg6 with
      | none => rfl
      | some gw => exfalso; obtain ⟨_, _, hmem, _⟩ := hrt gw hsg; cases hmem
    subst hsg6None
    have hstep0 : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices q0 ev q' := by
      simpa [hostConfigWithStatic] using hstep
    have hk1 := cap_v6_runs_keep (.snoc (.nil rfl) hstep0) (fun e he => by
      rw [List.mem_singleton.mp he]; exact Whole.not_setsHost_of_above_nil habv)
    have hhc1 : ({ st0 with q := q' } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 :=
      (cap_v6_hostConfig_keep (st := st) (q := q') (hk1.1.trans hq0_6) (hk1.2.1.trans hlb0) (hk1.2.2.1.trans hto0) (hk1.2.2.2.trans hgw0)).trans atSt.hostConfig_eq
    let evE : IpEvolvedEv := .normal ev
    have hstepE : IpEvolvedStep c₀ st0 evE { st0 with q := q' } :=
      IpEvolvedStep.normal (Whole.not_setsHost_of_above_nil habv) q' hnr (by change Whole.Step (st0.hostConfig c₀) _ _ _ _; rw [hhc0]; exact hstep0)
    have hrun1a : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
        ((l ++ pre) ++ [evE]) { st0 with q := q' } := .snoc hrunPre hstepE
    have hrunInit1a : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ ((l ++ pre) ++ [evE]) { st0 with q := q' } :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun1a
    have hrun1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
        (l ++ (pre ++ [evE])) { st0 with q := q' } := by simpa [List.append_assoc] using hrun1a
    have hbelE : ipEvolvedBelow c₀ evE = [.input (.ipv6 (wire p.val) mc)] := by
      rw [hlc_ne] at hbel; rw [ipEvolvedBelow_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ (Or.inl rfl)]; exact hbel
    have habvE : ipEvolvedAbove c₀ evE = [] := by
      rw [ipEvolvedAbove_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ (Or.inl rfl)]; exact habv
    have hdwnE : ipEvolvedDown c₀ evE = [] := by
      rw [ipEvolvedDown_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ (Or.inl rfl)]; exact hdwn
    have htmE_eq : ipEvolvedTime c₀ evE = (Whole.whole (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ipChoices).time ev :=
      ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ (Or.inl rfl)
    have hAt1 : r.At t (pre ++ [evE]) := by
      intro x hx tx htx; simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hAtPre x hx tx htx
      · change ipEvolvedTime c₀ evE = some tx at htx; rw [htmE_eq] at htx
        rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
        · rw [htn] at htx; cases htx
        · rw [hts] at htx; injection htx with htx; exact htx.symm
    have hlat1_le : r.latest (l ++ (pre ++ [evE])) ≤ s'.host.now.val ∧
        ((q'.aged = s'.host.now.val ∧ s'.host.now.val = r.latest (l ++ (pre ++ [evE]))) ∨ s'.host.now.val = t) := by
      rcases htm with ⟨htn, hnw⟩ | ⟨hts, hnw⟩
      · have hlat_eq : r.latest (l ++ (pre ++ [evE])) = r.latest (l ++ pre) := by
          rw [← List.append_assoc, IpLayerTop.latest_append, cap_v6_ev_latest_none _ (by rw [htmE_eq, htn]), Nat.max_zero]
        rw [hlat_eq, hnw]
        refine ⟨hlatPre_le, ?_⟩
        rcases hsyncPre with ⟨hag0, hlat0⟩ | h1t
        · have hag' : q'.aged = q0.aged := by
            have := IpLayerRuns.step_aged_at (t := q0.aged) hstep0 (Or.inl htn)
            rcases this with h | h <;> exact h
          exact Or.inl ⟨by rw [hag', hag0], hlat0⟩
        · exact Or.inr h1t
      · have hle1 : r.latest (l ++ pre) ≤ t :=
          cap_v6_latest_le_of_at (by rw [← atSt.now_eq, hclk]; exact Nat.le_max_right _ _) hAtPre
        refine ⟨?_, Or.inr (by exact hnw)⟩
        rw [← List.append_assoc, IpLayerTop.latest_append, cap_v6_ev_latest_some _ t (by rw [htmE_eq, hts]), hnw]
        omega
    rcases hres with ⟨rfl, hup, hdone⟩ | ⟨u, u', rfl, hup, hru, htr, hinv', hinv6'⟩ | ⟨rfl, hnow_t', hup, ⟨hhd⟩⟩
    · -- Outcome 1: `a = .Done`
      have hupE : ipEvolvedUp c₀ evE = [] := by
        rw [ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ (Or.inl rfl)]; exact hup
      have hkept1a : Kept r RfcFormIpReading.ipReading ((l ++ pre) ++ [evE])
          (h ++ .below (.Packet (.Ipv6 p mc)) :: Machines.Calls.answer .Done) :=
        ipNativeCap_kept_snoc hrunInit1a hkeptPre
          (by rw [hbelE]; simp [tookBelow, answer, RfcFormIpReading.ipReading, ipWire_eq_ev])
          (by rw [habvE]; simp [tookAbove, answer]) (by rw [hupE]; exact .nil) (by rw [hdwnE]; exact .nil)
      rcases hdone with ⟨hinv', hinv6'⟩ | ⟨ag, qa, ev2, sg6_2, q2, hnow_t', hag, hsil⟩
      · have hInvCap' : IpNativeCapInv c e4 e6 [] [] st.groups4 st.groups6 s' q' :=
          hinv'.toNative.toCap
        obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeCap_close_le (s' := s') (st' := { st0 with q := q' })
          atSt.runsInit (fun k r0 hm _ => atSt.inv.toNativeInv.sound k r0 hm)
          atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun1 hInvCap' hinv6'
          (by simpa [List.append_assoc] using hkept1a) hlat1_le.1 hAt1 hlat1_le.2
        exact ⟨es', (fun _ => ⟨c, e4, e6, [], [], st'', atSt'⟩), hAt', hOn', (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩
      · have hnrAg : ∀ e ∈ ag, ¬ e.Reconfig := fun e he =>
          Whole.not_reconfig_of_below_nil (H := .fixed (hostOf c e4 e6 st.groups4 st.groups6)) (ch := ipChoices) (hag.silent e he).1 (hag.silent e he).2.1
        have hrunAg := cap_v6_runs_append hrun1a
          (cap_v6_runs_normal_of_whole (st := { st0 with q := q' })
            hhc1 hnrAg (fun e he => Whole.not_setsHost_of_above_nil (hag.silent e he).2.1) hag.runs)
        have hsg62None : sg6_2 = none := by
          cases hsg : sg6_2 with
          | none => rfl
          | some gw => exfalso; obtain ⟨_, _, hmem, _⟩ := hsil.route_ok gw hsg; cases hmem
        subst hsg62None
        have hstep2 : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices qa ev2 q2 := by
          simpa [hostConfigWithStatic] using hsil.step
        let ev2E : IpEvolvedEv := .normal ev2
        have hstep2E : IpEvolvedStep c₀ { st0 with q := qa } ev2E { st0 with q := q2 } :=
          (IpEvolvedStep.normal (Whole.not_setsHost_of_above_nil hsil.above) q2 hsil.not_reconfig (by
            have hkA := cap_v6_runs_keep hag.runs fun e he => Whole.not_setsHost_of_above_nil (hag.silent e he).2.1
            have hhcQa : ({ st0 with q := qa } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 :=
              (cap_v6_hostConfig_keep (st := { st0 with q := q' }) (q := qa) hkA.1 hkA.2.1 hkA.2.2.1 hkA.2.2.2).trans hhc1
            change Whole.Step ({ st0 with q := qa }.hostConfig c₀) _ _ _ _; rw [hhcQa]; exact hstep2))
        have hrun2a := Machines.Rfc.Runs.snoc hrunAg hstep2E
        let suf := pre ++ ([evE] ++ ag.map .normal ++ [ev2E])
        have hrun2 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ suf) { st0 with q := q2 } := by
          simpa [suf, List.append_assoc] using hrun2a
        have hrunInitAg : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (((l ++ pre) ++ [evE]) ++ ag.map .normal) { st0 with q := qa } :=
          runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrunAg
        have hrunInit2a : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ ((((l ++ pre) ++ [evE]) ++ ag.map .normal) ++ [ev2E]) { st0 with q := q2 } :=
          runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun2a
        have hbel2 : ipEvolvedBelow c₀ ev2E = [] := by rw [ipEvolvedBelow_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ (Or.inl rfl)]; exact hsil.below
        have habv2 : ipEvolvedAbove c₀ ev2E = [] := by rw [ipEvolvedAbove_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ (Or.inl rfl)]; exact hsil.above
        have hup2 : ipEvolvedUp c₀ ev2E = [] := by rw [ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ (Or.inl rfl)]; exact hsil.up
        have hdwn2 : ipEvolvedDown c₀ ev2E = [] := by rw [ipEvolvedDown_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ (Or.inl rfl)]; exact hsil.down
        have hkept2 : Kept r RfcFormIpReading.ipReading (l ++ suf) (h ++ .below (.Packet (.Ipv6 p mc)) :: Machines.Calls.answer .Done) := by
          have hB_ag : (ag.map IpEvolvedEv.normal).flatMap (ipEvolvedBelow c₀) = [] := List.flatMap_eq_nil_iff.mpr fun e he => by
            obtain ⟨ew, hew, rfl⟩ := List.mem_map.mp he; rw [ipEvolvedBelow_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ew _ (Or.inl rfl)]; exact (hag.silent ew hew).1
          have hA_ag : (ag.map IpEvolvedEv.normal).flatMap (ipEvolvedAbove c₀) = [] := List.flatMap_eq_nil_iff.mpr fun e he => by
            obtain ⟨ew, hew, rfl⟩ := List.mem_map.mp he; rw [ipEvolvedAbove_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ew _ (Or.inl rfl)]; exact (hag.silent ew hew).2.1
          have hU_ag : (ag.map IpEvolvedEv.normal).flatMap (ipEvolvedUp c₀) = [] := List.flatMap_eq_nil_iff.mpr fun e he => by
            obtain ⟨ew, hew, rfl⟩ := List.mem_map.mp he; rw [ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ew _ (Or.inl rfl)]; exact (hag.silent ew hew).2.2.1
          have hD_ag : (ag.map IpEvolvedEv.normal).flatMap (ipEvolvedDown c₀) = [] := List.flatMap_eq_nil_iff.mpr fun e he => by
            obtain ⟨ew, hew, rfl⟩ := List.mem_map.mp he; rw [ipEvolvedDown_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ew _ (Or.inl rfl)]; exact (hag.silent ew hew).2.2.2.1
          have hkeptAg := cap_v6_kept_append hrunInitAg hkept1a hB_ag hA_ag hU_ag hD_ag
          have hkept2' := ipNativeCap_kept_snoc (xs := []) hrunInit2a hkeptAg
            (by simpa [tookBelow] using hbel2) (by simpa [tookAbove] using habv2)
            (by simp [ups, hup2]) (by simp [downs, hdwn2])
          simpa [suf, List.append_assoc] using hkept2'
        have hAt2 : r.At t suf := by
          intro x hx tx htx; simp only [suf, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | (rfl | hx) | rfl
          · exact hAtPre x hx tx htx
          · exact hAt1 evE (by simp) tx htx
          · obtain ⟨ew, hew, rfl⟩ := List.mem_map.mp hx
            change ipEvolvedTime c₀ (.normal ew) = some tx at htx
            rw [ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ew _ (Or.inl rfl), (hag.silent ew hew).2.2.2.2.1] at htx
            injection htx with htx; exact htx.symm
          · have htm2e : ipEvolvedTime c₀ ev2E = (Whole.whole (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ipChoices).time ev2 :=
              ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ (Or.inl rfl)
            change ipEvolvedTime c₀ ev2E = some tx at htx; rw [htm2e] at htx
            rcases hsil.time with htn | hts
            · rw [htn] at htx; cases htx
            · rw [hts] at htx; injection htx with htx; exact htx.symm
        have hnow_t : s'.host.now.val = t := hnow_t'
        have hlat2_le : r.latest (l ++ suf) ≤ s'.host.now.val := by
          rw [hnow_t]; exact cap_v6_latest_le_of_at (by rw [← atSt.now_eq, hclk]; exact Nat.le_max_right _ _) hAt2
        have hInvCap2 : IpNativeCapInv c e4 e6 [] [] st.groups4 st.groups6 s' q2 :=
          hsil.inv.toNative.toCap
        obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeCap_close_le (s' := s') (st' := { st0 with q := q2 })
          atSt.runsInit (fun k r0 hm _ => atSt.inv.toNativeInv.sound k r0 hm)
          atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun2 hInvCap2 hsil.table hkept2 hlat2_le hAt2 (Or.inr hnow_t)
        exact ⟨es', (fun _ => ⟨c, e4, e6, [], [], st'', atSt'⟩), hAt', hOn', (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩
    · -- Outcome 2: `a = .Up u`
      have hupE : ipEvolvedUp c₀ evE = [u'] := by
        rw [ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ (Or.inl rfl)]; exact hup
      have hkept1 : Kept r RfcFormIpReading.ipReading (l ++ (pre ++ [evE]))
          (h ++ .below (.Packet (.Ipv6 p mc)) :: Machines.Calls.answer (.Up u)) := by
        rw [← List.append_assoc]
        exact ipNativeCap_kept_snoc hrunInit1a hkeptPre
          (by rw [hbelE]; simp [tookBelow, answer, RfcFormIpReading.ipReading, ipWire_eq_ev])
          (by rw [habvE]; simp [tookAbove, answer])
          (by rw [hupE]; exact .cons (readUp6_to_reading u u' hru) .nil)
          (by rw [hdwnE]; exact .nil)
      have hInvCap' : IpNativeCapInv c e4 e6 [] [] st.groups4 st.groups6 s' q' :=
        hinv'.toNative.toCap
      obtain ⟨es', st'', atSt', hAt', hOn', hG4, hG6⟩ := ipNativeCap_close_le (s' := s') (st' := { st0 with q := q' })
        atSt.runsInit (fun k r0 hm _ => atSt.inv.toNativeInv.sound k r0 hm)
        atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun1 hInvCap' hinv6' hkept1 hlat1_le.1 hAt1 hlat1_le.2
      have hupward : ∃ up, u = .Upward up := by cases hu : u with | Upward up => exact ⟨up, rfl⟩ | ProbeDue _ _ => rw [hu] at hru; exact False.elim hru
      have herr_now : ∀ pr er, u = .Upward (.Error pr er) → min now.val (U64.max - 1) ≤ s'.host.now.val := by
        intro pr er hu; rw [hu] at hru
        rcases htm with ⟨htn, _⟩ | ⟨_, hnw⟩
        · exfalso
          cases u' with
          | upward up' =>
            cases up' with
            | error _ _ =>
              cases ev with
              | recv6 _ _ out0 =>
                simp only [Whole.whole, Machines.Rfc.ofSteps] at hup
                cases out0 with
                | none | transport _ _ => cases hup
                | error _ _ =>
                  rcases hstep0.1 with ⟨hrec, _⟩ | ⟨_, hc, _⟩
                  · exact hrec
                  · cases hc
              | icmp6 _ _ _ _ _ _ | frag6 _ _ _ _ _ | reject6 _ _ _ _ _ | dropFull6 _ _ _ => cases htn
              | _ => exact absurd hbel (by simp [Whole.whole, Machines.Rfc.ofSteps])
            | _ => exact False.elim hru
          | _ => exact False.elim hru
        · rw [hnw, hclk]; exact Nat.le_max_left _ _
      refine ⟨es', (fun _ => ⟨c, e4, e6, [], [], st'', atSt'⟩), hAt', hOn', (fun h0 => by cases h0), fun x hx why hbu => ?_⟩
      injection hx with hx; subst hx
      obtain ⟨s'', es2, hrf, _, hrel', hAt2, hOn2⟩ := ipNativeCapEvolvedRel_refused_v6 now h576 u atSt'
        (fun pr dg hu => by obtain ⟨_, _, hacc, hlim⟩ := htr pr dg hu; exact ⟨⟨pr.val, hacc.choose, by rw [hG4, hG6]; exact hacc.choose_spec⟩, hlim⟩)
        herr_now hupward why hbu
      exact ⟨s'', es2, hrf, hrel', hAt2, hOn2⟩
    · -- Outcome 3: `a = .Held`
      have hupE : ipEvolvedUp c₀ evE = [] := by
        rw [ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ (Or.inl rfl)]; exact hup
      have hkept1 : Kept r RfcFormIpReading.ipReading (l ++ (pre ++ [evE])) (h ++ [.below (.Packet (.Ipv6 p mc))]) := by
        rw [← List.append_assoc]
        exact ipNativeCap_kept_snoc hrunInit1a hkeptPre
          (by rw [hbelE]; simp [tookBelow, RfcFormIpReading.ipReading, ipWire_eq_ev])
          (by rw [habvE]; simp [tookAbove]) (by rw [hupE]; exact .nil) (by rw [hdwnE]; exact .nil)
      have hnow_t : s'.host.now.val = t := hnow_t'
      have hnow1 : s'.host.now.val = r.latest (l ++ (pre ++ [evE])) := by
        rw [← List.append_assoc, IpLayerTop.latest_append]
        rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
        · exfalso
          have hh0 := hinv1.heldNone; have hh1 := hhd.heldEq
          cases ev with
          | recv6 _ _ _ =>
            have hq_eq : q' = q0 := hstep0.2
            have : q0.held = some hhd.k := by rw [← hq_eq]; exact hh1
            rw [hh0] at this; cases this
          | icmp6 _ _ _ _ _ _ | frag6 _ _ _ _ _ | reject6 _ _ _ _ _ | dropFull6 _ _ _ => cases htn
          | _ => exact absurd hbel (by simp [Whole.whole, Machines.Rfc.ofSteps])
        · rw [cap_v6_ev_latest_some _ t (by rw [htmE_eq, hts]), hnow_t]
          have hle1 : r.latest (l ++ pre) ≤ t :=
            cap_v6_latest_le_of_at (by rw [← atSt.now_eq, hclk]; exact Nat.le_max_right _ _) hAtPre
          omega
      let qRel : Whole.State := { q' with reasm := q'.reasm.filter (fun e => decide (e.1 ≠ hhd.k)), held := none }
      obtain ⟨evC, hstepC, hbelC, habvC, htmC⟩ : ∃ evC : Whole.Ev,
          Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices q' evC
            { q' with reasm := q'.reasm.filter (fun e => decide (e.1 ≠ hhd.k)), held := none } ∧
          ipEvolvedBelow c₀ (.normal evC) = [] ∧ ipEvolvedAbove c₀ (.normal evC) = [] ∧
          (ipEvolvedTime c₀ (.normal evC) = none ∨ ipEvolvedTime c₀ (.normal evC) = some t) := by
        rcases hhd.outcome with ⟨pr, rec6, hrecv, hno58, _, _⟩ | ⟨pos, out, pr, x, hacc58, hrecv, _, hans, _⟩
        · exact ⟨.completeReasm6 hhd.k (wire hhd.unit.val) (castOf hhd.cast != .unicast) (.transport pr rec6),
            ⟨hhd.r, hhd.n, hhd.z, hhd.body, hhd.code, hhd.memQ, hhd.kV6, hhd.notAbandoned, hhd.notTooLong,
              hhd.finished, hhd.reasmBody, hhd.reasmEcn, hhd.fullEq, hhd.linkEq, hrecv, hno58, by simp [hhd.heldEq]⟩,
            rfl, rfl, Or.inl rfl⟩
        · exact ⟨.completeReasmIcmp6 t hhd.k (wire hhd.unit.val) (castOf hhd.cast != .unicast) out (.toUpperLayer pr x) [],
            ⟨hhd.r, hhd.n, hhd.z, hhd.body, hhd.code, hhd.memQ, hhd.kV6, hhd.notAbandoned, hhd.notTooLong,
              hhd.finished, hhd.reasmBody, hhd.reasmEcn, hhd.fullEq, hhd.linkEq, hrecv, pos,
              q'.paths, q'.sent6Frag, hacc58, hans q' t q'.paths q'.sent6 q'.sent6Frag, by simp [hhd.heldEq]⟩,
            rfl, rfl, Or.inr rfl⟩
      let evD : IpEvolvedEv := .normal evC
      have hnrC : ¬ evC.Reconfig :=
        Whole.not_reconfig_of_below_nil (H := hostsOfConfig c₀ c₀.gateway4 [] [] [] ⟨[], [], none, none⟩) (ch := ipChoices) hbelC habvC
      have hrunD : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ ((pre ++ [evE]) ++ [evD])) { st0 with q := qRel } := by
        rw [← List.append_assoc]
        have hpreD : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ (pre ++ [evE])) { st0 with q := q' } := by
          simpa [List.append_assoc] using hrunInit1a
        exact .snoc hpreD
          (IpEvolvedStep.normal (Whole.not_setsHost_of_above_nil habvC) qRel hnrC (by change Whole.Step ({ st0 with q := q' }.hostConfig c₀) _ _ _ _; rw [hhc1]; exact hstepC))
      obtain ⟨r', hrel_post⟩ := reasm_release_spec mem hhd.rCfg s'.reasm
        (q'.reasm.filter (fun e => decide (e.1 ≠ hhd.k))) hhd.idx hhd.k hhd.heldInv
      have hinvRel := hhd.inv_on_free r' hrel_post.inv hrel_post.count_eq hrel_post.data_max_eq hrel_post.holding_count
      have howedRel : ∀ f ∈ qRel.owed, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0 := fun f hf => by
        rw [← hmtu0]; exact hinvRel.owedWire f hf
      have hAtEvD : r.At t [evD] := fun x hx tx htx => by
        have hxe := List.mem_singleton.mp hx; rw [hxe] at htx; change ipEvolvedTime c₀ evD = some tx at htx
        rcases htmC with htn | hts
        · rw [htn] at htx; cases htx
        · rw [hts] at htx; injection htx with htx; exact htx.symm
      have hAtD : r.At t ((pre ++ [evE]) ++ [evD]) := by
        intro x hx tx htx; rcases List.mem_append.mp hx with hx | hx
        · exact hAt1 x hx tx htx
        · exact hAtEvD x hx tx htx
      have hOn1 : OnTime r l (pre ++ [evE]) t t :=
        cap_onTime_of_own_drop ⟨hbelC, habvC⟩ hAtEvD
          (ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.toNativeInv.sound k r0 hm) hrunD rfl howedRel hAtD)
      refine ⟨pre ++ [evE], (fun h0 => absurd rfl h0), hAt1, hOn1, fun _ => ?_, (fun _ h0 => by cases h0)⟩
      exact ipNativeCapEvolvedRel_heldThen_v6 (st := { st0 with q := q' }) now h576
        atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq
        hrun1 hkept1 hnow1 (by rw [hnow_t, hclk]; exact Nat.le_max_left _ _)
        hhd

end CapArriveV6

end StackGlue.Poll
