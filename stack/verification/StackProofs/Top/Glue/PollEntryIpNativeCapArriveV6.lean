import StackProofs.Top.Glue.PollEntryIpNativeCapArriveHeld
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedArriveV6

/-!
High-MTU (`576..65535`) IPv6 packet arrival on `IpNativeCapEvolvedAt` with
empty static routes (`r4 = [] ∧ r6 = []`), reusing `v6_arrive_evolved` on the
shadow `IpEvolvedInv` and lifting every native call, `HeldThen`, `refused`,
and `LeftOwed` control-only drop back to the real capacity-aware state.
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
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {l es : List IpEvolvedEv} {st st' : IpEvolvedState}
    (h1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀) l st)
    (h2 : Machines.Rfc.Runs (· = st) (IpNativeEvolvedStep c₀) es st') :
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀) (l ++ es) st' := by
  induction h2 with
  | nil h0 => subst h0; simpa using h1
  | snoc _ hstep ih => rw [← List.append_assoc]; exact .snoc ih hstep

/-- Steps by events that set neither the loopback setting nor the reassembly timeout keep both, and
the IPv4 default gateway. -/
private theorem cap_v6_runs_keep {cfg : HostConfig} {q0 q' : Whole.State} {es : List Whole.Ev}
    (runs : Machines.Rfc.Runs (· = q0) (Whole.Step cfg ipChoices) es q')
    (quiet : ∀ e ∈ es, ¬ e.SetsHost) :
    q'.loopback = q0.loopback ∧ q'.timeout4 = q0.timeout4 ∧ q'.gateway4 = q0.gateway4 := by
  induction runs with
  | nil same => subst same; exact ⟨rfl, rfl, rfl⟩
  | @snoc pre qa qb e _ step ih =>
    obtain ⟨lb, tm, gw⟩ := ih fun x member => quiet x (List.mem_append_left _ member)
    have sets := quiet e (List.mem_append_right _ List.mem_cons_self)
    have keeps : e.loopbackAfter qa.loopback = qa.loopback ∧ e.timeout4After qa.timeout4 = qa.timeout4 := by
      cases e <;> first | exact ⟨rfl, rfl⟩ | exact absurd trivial sets
    exact ⟨(Whole.step_loopback step).trans (keeps.1.trans lb), (Whole.step_timeout4 step).trans (keeps.2.trans tm),
      (Whole.step_gateway4 step).trans gw⟩

/-- A model state with the six, loopback setting, reassembly timeout and IPv4 default gateway of `st.q`
reads the host `st` reads. -/
private theorem cap_v6_hostConfig_keep {c₀ : Config} {st : IpEvolvedState} {q : Whole.State}
    (six : q.six = st.q.six) (lb : q.loopback = st.q.loopback) (tm : q.timeout4 = st.q.timeout4)
    (gw : q.gateway4 = st.q.gateway4) :
    ({ st with q := q } : IpEvolvedState).hostConfig c₀ = st.hostConfig c₀ := by
  simp only [IpEvolvedState.hostConfig, IpEvolvedState.hosts, Whole.Hosts.now, six, lb, tm, gw]

private theorem cap_v6_runs_normal_of_shadow_whole
    {c₀ : Config} {g4 : List U32} {g6 : List U128}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {s_six : Configured6}
    {st : IpEvolvedState} {ws : List Whole.Ev} {qSh' : Whole.State}
    (hhc : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (hnr : ∀ e ∈ ws, ¬ e.Reconfig) (hns : ∀ e ∈ ws, ¬ e.SetsHost)
    (hRuns : Machines.Rfc.Runs (· = withShadowQSix st.q s_six e6)
      (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) ws qSh') :
    Machines.Rfc.Runs (· = st) (IpNativeEvolvedStep c₀)
      (ws.map .normal) { st with q := { qSh' with six := st.q.six } } := by
  induction hRuns with
  | nil hi => subst hi; exact .nil rfl
  | @snoc pre qa qb e hpre hs ih =>
    have hnr_pre : ∀ x ∈ pre, ¬ x.Reconfig := fun x hx => hnr x (List.mem_append_left _ hx)
    have hns_pre : ∀ x ∈ pre, ¬ x.SetsHost := fun x hx => hns x (List.mem_append_left _ hx)
    have hnr_e : ¬ e.Reconfig := hnr e (List.mem_append_right _ (by simp))
    have hk := cap_v6_runs_keep hpre hns_pre
    have hstepReal := (wholeStep_lift_six hs st.q.six).2
    rw [List.map_append, List.map_singleton]
    exact (ih hnr_pre hns_pre).snoc ⟨(hns e (List.mem_append_right _ (List.mem_singleton_self _))), { qb with six := st.q.six }, (Whole.hostStep_iff hnr_e).2 (by
      change Whole.Step ({ st with q := { qa with six := st.q.six } }.hostConfig c₀) ipChoices
        { qa with six := st.q.six } e { qb with six := st.q.six }
      have hhcA : ({ st with q := { qa with six := st.q.six } } : IpEvolvedState).hostConfig c₀ =
          st.hostConfig c₀ :=
            cap_v6_hostConfig_keep (st := st) (q := { qa with six := st.q.six }) rfl hk.1 hk.2.1 hk.2.2
      rw [hhcA, hhc]; exact hstepReal), rfl⟩

private theorem cap_v6_kept_append
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : Whole.Six}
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
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : Whole.Six}
    {l es : List IpEvolvedEv} {t : Nat}
    (h576 : 576 ≤ c₀.mtu.val)
    (hl : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest l ≤ t)
    (hAt : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At t es) :
    (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es) ≤ t := by
  rw [ipNativeEvolvedRfc_eq_evolved_of_ge_96 (by omega)] at hl hAt ⊢
  exact ipEvolved_latest_le_of_at hl hAt

private theorem cap_v6_ev_latest_none
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : Whole.Six}
    (ev : IpEvolvedEv) (h : ipEvolvedTime c₀ ev = none) :
    (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest [ev] = 0 := by
  simp [Machines.Rfc.latest, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, h]

private theorem cap_v6_ev_latest_some
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : Whole.Six}
    (ev : IpEvolvedEv) (t : Nat) (h : ipEvolvedTime c₀ ev = some t) :
    (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest [ev] = t := by
  simp [Machines.Rfc.latest, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, h]

/-- High-MTU (`576..65535`) empty-route IPv6 packet arrival on `IpNativeCapEvolvedAt`. -/
theorem ipNativeCapEvolvedAt_arrive_v6_empty_of_ge_576
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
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
    have hNowMax : s.host.now.val < U64.max := atSt.inv.shadowInv.nowBelowMax
    rw [hclk]; omega
  have hmtu0 : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have hunf := atSt.unfinished
  have hInvSh : IpEvolvedInv c e4 e6 [] [] st.groups4 st.groups6 (withShadowSix s e6) (withShadowQSix st.q s.host.six e6) :=
    atSt.inv.shadowInv.toEvolved (Or.inl h576c)
  let lc : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
  have hcast6 : cast6 mc = ok lc := by unfold cast6; dsimp only [lc]; cases mc <;> rfl
  have hlc_ne : (IpLayerV4.castOf lc != .unicast) = mc := by dsimp only [lc]; cases mc <;> simp [IpLayerV4.castOf, bne]
  have hr6z : (s.host.routes6_len != 0#usize) = false := by
    have hlen : ([] : List routes.Route6).length = s.host.routes6_len.val := by
      rw [← hInvSh.routes6Take]; unfold liveRoutes6
      dsimp only [withShadowSix, withSixLimIp, withSixLimHost]
      rw [List.length_take, s.host.routes6.property]; exact Nat.min_eq_left hInvSh.routes6Len
    have hv : s.host.routes6_len = 0#usize := UScalar.eq_of_val_eq hlen.symm
    simp [hv]
  obtain ⟨a, sSh', harr6Sh, _, hbody6⟩ := v6_arrive_evolved (withShadowSix s e6) (withShadowQSix st.q s.host.six e6)
    hInvSh atSt.v6_entries hunf hInvSh.owed.count_pos (Or.inr rfl) (callNow now) t ht ht_lt lc p
  obtain ⟨s', hv6Real, hSix', hLim', hShEq'⟩ :=
    sixLim_transport (f := fun s0 => v6.arrive mem s0 (callNow now) lc p)
      (fun s0 x lim => v6_arrive_sixLim mem s0 (callNow now) lc p x lim) harr6Sh
  have harr : m.arrive s now (.Packet (.Ipv6 p mc)) = ok (a, s') := by
    change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      mem s now (.Packet (.Ipv6 p mc)) = ok (a, s')
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    simp only [call_time_eq, hr6z, Bool.false_eq_true, ↓reduceIte, hcast6, Std.bind_ok, bind_ok]
    exact hv6Real
  have hInvFromSh : ∀ (qSh' : Whole.State),
      qSh'.six = shadowQSixOf e6 s.host.six →
      IpEvolvedInv c e4 e6 [] [] st.groups4 st.groups6 sSh' qSh' →
      IpNativeCapInv c e4 e6 [] [] st.groups4 st.groups6 s' { qSh' with six := st.q.six } := fun qSh' hq6 hi =>
    atSt.inv.of_shadowStep (s' := s') (qSh' := qSh') hSix' hLim' hq6 (hShEq'.symm ▸ hi.toNative)
  have hs'NowEq : s'.host.now = sSh'.host.now := congrArg (fun u => u.host.now) hShEq'
  refine ⟨a, s', harr, by cases a <;> trivial, ?_⟩
  rcases hbody6 with ⟨rfl, hs'_eqSh, hfits, hctrl6⟩ |
      ⟨s1Sh, q0Sh, pre, hpre, hinv1Sh, hinv6_1, ev, sg6, q'Sh, hnr, hrt, htm_rt, hstepSh, hbel, habv, hdwn, htm, hres⟩
  · -- Branch 1: `LeftOwed` control-only bailout
    right
    have hs'_eq : s' = s := withShadowSix_eq_imp_eq (hShEq'.trans hs'_eqSh) hSix' hLim'
    have hkeptOff : Kept r RfcFormIpReading.ipReading (l ++ []) (h ++ [.offered (.Packet (.Ipv6 p mc))]) := by
      simpa using cap_kept_pending_below (.Packet (.Ipv6 p mc)) atSt.kept
    have hnow_le : r.latest (l ++ []) ≤ s.host.now.val := by rw [List.append_nil, ← atSt.now_eq]
    obtain ⟨es', st'', atSt', hAt', hOn', groups4, groups6⟩ := ipNativeCap_close_le (s' := s) (st' := st)
      atSt.runsInit (fun k r0 hm _ => atSt.inv.shadowInv.sound k r0 hm)
      atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq
      (by simpa using atSt.runs) atSt.inv atSt.v6_entries hkeptOff hnow_le (fun _ hx => by cases hx)
      (Or.inl ⟨atSt.aged, by simpa using atSt.now_eq⟩)
    exact ⟨rfl,
      cap_owesOrHeldBack_of_shadow (ip_owes_of_fits_evolved (plain4 := (.inr rfl)) hInvSh atSt.v6_entries hunf hmtu0
        (Or.inl rfl) (routes4NoBcastTie_nil e4) now hfits),
      es', controlOnly_of_capAt atSt' (by rw [groups4, groups6]; exact hctrl6),
      by rw [hs'_eq]; exact ⟨c, e4, e6, [], [], st'', atSt'⟩, hAt', hOn'⟩
  · -- Branch 2: Normal arrival
    left
    let q0 : Whole.State := { q0Sh with six := st.q.six }
    let st0 : IpEvolvedState := { st with q := q0 }
    have hpre_facts : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀) (l ++ pre) st0 ∧
        Kept r RfcFormIpReading.ipReading (l ++ pre) h ∧ r.At t pre ∧
        r.latest (l ++ pre) ≤ s1Sh.host.now.val ∧
        ((q0Sh.aged = s1Sh.host.now.val ∧ s1Sh.host.now.val = r.latest (l ++ pre)) ∨ s1Sh.host.now.val = t) ∧
        q0Sh.six = (withShadowQSix st.q s.host.six e6).six := by
      rcases hpre with (⟨rfl, hs1_eq0, rfl⟩ | ⟨k_e, owe, sg6_e, rfl, hrt_e, hst_e, hnow_e⟩) | ⟨preW, rfl, hsp⟩
      · refine ⟨by simpa [st0, q0, withShadowQSix] using atSt.runs, by simpa using atSt.kept, (fun _ hx => by cases hx), ?_, ?_, rfl⟩
        · rw [List.append_nil, ← atSt.now_eq, hs1_eq0]; rfl
        · left; exact ⟨by rw [hs1_eq0]; exact atSt.aged, by rw [List.append_nil, hs1_eq0]; exact atSt.now_eq⟩
      · have hsg6eNone : sg6_e = none := by
          cases hsg : sg6_e with
          | none => rfl
          | some gw => exfalso; obtain ⟨_, _, hmem, _⟩ := hrt_e gw hsg; cases hmem
        subst hsg6eNone
        obtain ⟨hq0_6, hst_eReal⟩ := wholeStep_lift_six (by simpa [hostConfigWithStatic] using hst_e) st.q.six
        let evP := IpEvolvedEv.routed (.expireReasm6 t k_e owe) t none none
        have hstepP : IpNativeEvolvedStep c₀ st evP st0 :=
          ⟨id, (by intro hr; cases hr), Or.inr rfl, (fun _ hc => by cases hc), (fun _ hc => by cases hc),
           q0, by rw [atSt.hostConfig_eq]; exact hst_eReal, rfl⟩
        have hrunP : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀) (l ++ [evP]) st0 :=
          .snoc atSt.runs hstepP
        have hrunInitP : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [evP]) st0 :=
          runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrunP
        have hkeptP : Kept r RfcFormIpReading.ipReading (l ++ [evP]) h := by
          simpa using ipNativeCap_kept_snoc (xs := []) hrunInitP atSt.kept rfl rfl .nil .nil
        have hAtP : r.At t [evP] := fun x hx tx htx => by
          have hxe := List.mem_singleton.mp hx; rw [hxe] at htx
          change some t = some tx at htx; injection htx with htx; exact htx.symm
        have hlatP : r.latest (l ++ [evP]) ≤ s1Sh.host.now.val := by
          rw [hnow_e]; exact cap_v6_latest_le_of_at h576 (by rw [← atSt.now_eq, hclk]; exact Nat.le_max_right _ _) hAtP
        exact ⟨hrunP, hkeptP, hAtP, hlatP, Or.inr hnow_e, hq0_6⟩
      · have hrunP : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀) (l ++ preW.map .normal) st0 :=
          cap_v6_runs_append atSt.runs (cap_v6_runs_normal_of_shadow_whole (s_six := s.host.six) atSt.hostConfig_eq hsp.no_reconfig
            (fun e he => Whole.not_setsHost_of_above_nil (List.flatMap_eq_nil_iff.mp hsp.above_nil e he)) hsp.runs)
        have hrunInitP : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ preW.map .normal) st0 :=
          runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrunP
        have hq0_6 : q0Sh.six = (withShadowQSix st.q s.host.six e6).six := by
          have hr := hsp.runs; clear * - hr; induction hr with
          | nil hi => subst hi; rfl | snoc _ hs0 ih => exact (Whole.step_six hs0).trans ih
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
        · have hq0_eq : q0Sh = withShadowQSix st.q s.host.six e6 := by
            have hr0 := hsp.runs; generalize hl0 : ([] : List Whole.Ev) = l0 at hr0
            cases hr0 with | nil h => exact h | snoc _ _ => simp at hl0
          have hlatP : r.latest (l ++ [].map .normal) ≤ s1Sh.host.now.val := by
            simp only [List.map_nil, List.append_nil]; rw [← atSt.now_eq, hs1_now]; rfl
          have hsyncP : (q0Sh.aged = s1Sh.host.now.val ∧ s1Sh.host.now.val = r.latest (l ++ [].map .normal)) ∨ s1Sh.host.now.val = t :=
            Or.inl ⟨by rw [hq0_eq, hs1_now]; exact atSt.aged,
              by simp only [List.map_nil, List.append_nil]; rw [hs1_now]; exact atSt.now_eq⟩
          exact ⟨hrunP, hkeptP, hAtP, hlatP, hsyncP, hq0_6⟩
        · have hlatP : r.latest (l ++ preW.map .normal) ≤ s1Sh.host.now.val := by
            rw [hs1_t]; exact cap_v6_latest_le_of_at h576 (by rw [← atSt.now_eq, hclk]; exact Nat.le_max_right _ _) hAtP
          exact ⟨hrunP, hkeptP, hAtP, hlatP, Or.inr hs1_t, hq0_6⟩
    obtain ⟨hrunPre, hkeptPre, hAtPre, hlatPre_le, hsyncPre, hq0_6⟩ := hpre_facts
    have hlb0 : q0Sh.loopback = st.q.loopback := hinv1Sh.loopback.trans atSt.inv.shadowInv.loopback.symm
    have hto0 : q0Sh.timeout4 = st.q.timeout4 := hinv1Sh.timeout4.trans atSt.inv.shadowInv.timeout4.symm
    have hgw0 : q0Sh.gateway4 = st.q.gateway4 := hinv1Sh.gateway4.trans atSt.inv.shadowInv.gateway4.symm
    have hhc0 : st0.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 :=
      (cap_v6_hostConfig_keep (st := st) (q := st0.q) rfl hlb0 hto0 hgw0).trans atSt.hostConfig_eq
    have hsg6None : sg6 = none := by
      cases hsg : sg6 with
      | none => rfl
      | some gw => exfalso; obtain ⟨_, _, hmem, _⟩ := hrt gw hsg; cases hmem
    subst hsg6None
    have hstepSh0 : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices q0Sh ev q'Sh := by
      simpa [hostConfigWithStatic] using hstepSh
    obtain ⟨hq'6, hstepReal⟩ := wholeStep_lift_six hstepSh0 st.q.six
    let q' : Whole.State := { q'Sh with six := st.q.six }
    have hq'ShEq : withShadowQSix q' s.host.six e6 = q'Sh := by
      cases q'Sh; simp only [q', withShadowQSix, Whole.State.mk.injEq, true_and, and_true]; exact (hq'6.trans hq0_6).symm
    have hk1 := cap_v6_runs_keep (.snoc (.nil rfl) hstepSh0) (fun e he => by
      rw [List.mem_singleton.mp he]; exact Whole.not_setsHost_of_above_nil habv)
    have hhc1 : ({ st0 with q := q' } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 :=
      (cap_v6_hostConfig_keep (st := st) (q := q') rfl (hk1.1.trans hlb0) (hk1.2.1.trans hto0) (hk1.2.2.trans hgw0)).trans atSt.hostConfig_eq
    let evE : IpEvolvedEv := .normal ev
    have hstepE : IpNativeEvolvedStep c₀ st0 evE { st0 with q := q' } :=
      ⟨(Whole.not_setsHost_of_above_nil habv), q', (Whole.hostStep_iff hnr).2 (by change Whole.Step (st0.hostConfig c₀) _ _ _ _; rw [hhc0]; exact hstepReal), rfl⟩
    have hrun1a : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
        ((l ++ pre) ++ [evE]) { st0 with q := q' } := .snoc hrunPre hstepE
    have hrunInit1a : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ ((l ++ pre) ++ [evE]) { st0 with q := q' } :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun1a
    have hrun1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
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
        rw [hlat_eq, hs'NowEq, hnw]
        refine ⟨hlatPre_le, ?_⟩
        rcases hsyncPre with ⟨hag0, hlat0⟩ | h1t
        · have hag' : q'Sh.aged = q0Sh.aged := by
            have := IpLayerRuns.step_aged_at (t := q0Sh.aged) hstepSh0 (Or.inl htn)
            rcases this with h | h <;> exact h
          exact Or.inl ⟨by change q'Sh.aged = _; rw [hag', hag0], hlat0⟩
        · exact Or.inr h1t
      · have hle1 : r.latest (l ++ pre) ≤ t :=
          cap_v6_latest_le_of_at h576 (by rw [← atSt.now_eq, hclk]; exact Nat.le_max_right _ _) hAtPre
        refine ⟨?_, Or.inr (by rw [hs'NowEq]; exact hnw)⟩
        rw [← List.append_assoc, IpLayerTop.latest_append, cap_v6_ev_latest_some _ t (by rw [htmE_eq, hts]), hs'NowEq, hnw]
        omega
    rcases hres with ⟨rfl, hup, hdone⟩ | ⟨u, u', rfl, hup, hru, htr, hinv'Sh, hinv6'⟩ | ⟨rfl, hnow_tSh, hup, ⟨hhd⟩⟩
    · -- Outcome 1: `a = .Done`
      have hupE : ipEvolvedUp c₀ evE = [] := by
        rw [ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ (Or.inl rfl)]; exact hup
      have hkept1a : Kept r RfcFormIpReading.ipReading ((l ++ pre) ++ [evE])
          (h ++ .below (.Packet (.Ipv6 p mc)) :: Machines.Calls.answer .Done) :=
        ipNativeCap_kept_snoc hrunInit1a hkeptPre
          (by rw [hbelE]; simp [tookBelow, answer, RfcFormIpReading.ipReading, ipWire_eq_ev])
          (by rw [habvE]; simp [tookAbove, answer]) (by rw [hupE]; exact .nil) (by rw [hdwnE]; exact .nil)
      rcases hdone with ⟨hinv'Sh, hinv6'⟩ | ⟨ag, qaSh, ev2, sg6_2, q2Sh, hnow_tSh, hag, hsil⟩
      · have hInvCap' : IpNativeCapInv c e4 e6 [] [] st.groups4 st.groups6 s' q' :=
          hInvFromSh q'Sh (hq'6.trans hq0_6) hinv'Sh
        obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeCap_close_le (s' := s') (st' := { st0 with q := q' })
          atSt.runsInit (fun k r0 hm _ => atSt.inv.shadowInv.sound k r0 hm)
          atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun1 hInvCap' hinv6'
          (by simpa [List.append_assoc] using hkept1a) hlat1_le.1 hAt1 hlat1_le.2
        exact ⟨es', (fun _ => ⟨c, e4, e6, [], [], st'', atSt'⟩), hAt', hOn', (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩
      · have hnrAg : ∀ e ∈ ag, ¬ e.Reconfig := fun e he =>
          Whole.not_reconfig_of_below_nil (H := .fixed (hostOf c e4 e6 st.groups4 st.groups6)) (ch := ipChoices) (hag.silent e he).1 (hag.silent e he).2.1
        have hrunAg := cap_v6_runs_append hrun1a
          (cap_v6_runs_normal_of_shadow_whole (s_six := s.host.six) (st := { st0 with q := q' })
            hhc1 hnrAg (fun e he => Whole.not_setsHost_of_above_nil (hag.silent e he).2.1) (hq'ShEq ▸ hag.runs))
        have hqa_6 : qaSh.six = q'Sh.six := by
          have hr := hag.runs; clear * - hr; induction hr with
          | nil hi => subst hi; rfl | snoc _ hs0 ih => exact (Whole.step_six hs0).trans ih
        have hsg62None : sg6_2 = none := by
          cases hsg : sg6_2 with
          | none => rfl
          | some gw => exfalso; obtain ⟨_, _, hmem, _⟩ := hsil.route_ok gw hsg; cases hmem
        subst hsg62None
        obtain ⟨hq2_6, hstep2Real⟩ := wholeStep_lift_six (by simpa [hostConfigWithStatic] using hsil.step) st.q.six
        let qa : Whole.State := { qaSh with six := st.q.six }
        let q2 : Whole.State := { q2Sh with six := st.q.six }
        let ev2E : IpEvolvedEv := .normal ev2
        have hstep2E : IpNativeEvolvedStep c₀ { st0 with q := qa } ev2E { st0 with q := q2 } :=
          ⟨(Whole.not_setsHost_of_above_nil hsil.above), q2, (Whole.hostStep_iff hsil.not_reconfig).2 (by
            have hkA := cap_v6_runs_keep hag.runs fun e he => Whole.not_setsHost_of_above_nil (hag.silent e he).2.1
            have hhcQa : ({ st0 with q := qa } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 :=
              (cap_v6_hostConfig_keep (st := { st0 with q := q' }) (q := qa) rfl hkA.1 hkA.2.1 hkA.2.2).trans hhc1
            change Whole.Step ({ st0 with q := qa }.hostConfig c₀) _ _ _ _; rw [hhcQa]; exact hstep2Real), rfl⟩
        have hrun2a := Machines.Rfc.Runs.snoc hrunAg hstep2E
        let suf := pre ++ ([evE] ++ ag.map .normal ++ [ev2E])
        have hrun2 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀) (l ++ suf) { st0 with q := q2 } := by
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
            rw [ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ew _ (Or.inl rfl), (hag.silent ew hew).2.2.2.2] at htx
            injection htx with htx; exact htx.symm
          · have htm2e : ipEvolvedTime c₀ ev2E = (Whole.whole (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ipChoices).time ev2 :=
              ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ (Or.inl rfl)
            change ipEvolvedTime c₀ ev2E = some tx at htx; rw [htm2e] at htx
            rcases hsil.time with htn | hts
            · rw [htn] at htx; cases htx
            · rw [hts] at htx; injection htx with htx; exact htx.symm
        have hnow_t : s'.host.now.val = t := by rw [hs'NowEq]; exact hnow_tSh
        have hlat2_le : r.latest (l ++ suf) ≤ s'.host.now.val := by
          rw [hnow_t]; exact cap_v6_latest_le_of_at h576 (by rw [← atSt.now_eq, hclk]; exact Nat.le_max_right _ _) hAt2
        have hInvCap2 : IpNativeCapInv c e4 e6 [] [] st.groups4 st.groups6 s' q2 :=
          hInvFromSh q2Sh ((hq2_6.trans hqa_6).trans (hq'6.trans hq0_6)) hsil.inv
        obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeCap_close_le (s' := s') (st' := { st0 with q := q2 })
          atSt.runsInit (fun k r0 hm _ => atSt.inv.shadowInv.sound k r0 hm)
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
        hInvFromSh q'Sh (hq'6.trans hq0_6) hinv'Sh
      obtain ⟨es', st'', atSt', hAt', hOn', hG4, hG6⟩ := ipNativeCap_close_le (s' := s') (st' := { st0 with q := q' })
        atSt.runsInit (fun k r0 hm _ => atSt.inv.shadowInv.sound k r0 hm)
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
                  rcases hstepSh0.1 with ⟨hrec, _⟩ | ⟨_, hc, _⟩
                  · exact hrec
                  · cases hc
              | icmp6 _ _ _ _ _ _ | frag6 _ _ _ _ _ | reject6 _ _ _ _ _ | evictReasm6 _ _ _ _ _ _ => cases htn
              | _ => exact absurd hbel (by simp [Whole.whole, Machines.Rfc.ofSteps])
            | _ => exact False.elim hru
          | _ => exact False.elim hru
        · rw [hs'NowEq, hnw, hclk]; exact Nat.le_max_left _ _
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
      have hnow_t : s'.host.now.val = t := by rw [hs'NowEq]; exact hnow_tSh
      have hnow1 : s'.host.now.val = r.latest (l ++ (pre ++ [evE])) := by
        rw [← List.append_assoc, IpLayerTop.latest_append]
        rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
        · exfalso
          have hh0 := hinv1Sh.heldNone; have hh1 := hhd.heldEq
          cases ev with
          | recv6 _ _ _ =>
            have hq_eq : q'Sh = q0Sh := hstepSh0.2
            have : q0Sh.held = some hhd.k := by rw [← hq_eq]; exact hh1
            rw [hh0] at this; cases this
          | icmp6 _ _ _ _ _ _ | frag6 _ _ _ _ _ | reject6 _ _ _ _ _ | evictReasm6 _ _ _ _ _ _ => cases htn
          | _ => exact absurd hbel (by simp [Whole.whole, Machines.Rfc.ofSteps])
        · rw [cap_v6_ev_latest_some _ t (by rw [htmE_eq, hts]), hnow_t]
          have hle1 : r.latest (l ++ pre) ≤ t :=
            cap_v6_latest_le_of_at h576 (by rw [← atSt.now_eq, hclk]; exact Nat.le_max_right _ _) hAtPre
          omega
      let qRel : Whole.State := { q' with reasm := q'.reasm.filter (fun e => decide (e.1 ≠ hhd.k)), held := none }
      obtain ⟨evC, hstepCSh, hbelC, habvC, htmC⟩ : ∃ evC : Whole.Ev,
          Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices q'Sh evC
            { q'Sh with reasm := q'Sh.reasm.filter (fun e => decide (e.1 ≠ hhd.k)), held := none } ∧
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
              q'Sh.paths, q'Sh.sent6Frag, hacc58, hans q'Sh t q'Sh.paths q'Sh.sent6 q'Sh.sent6Frag, by simp [hhd.heldEq]⟩,
            rfl, rfl, Or.inr rfl⟩
      obtain ⟨_, hstepC⟩ := wholeStep_lift_six hstepCSh st.q.six
      let evD : IpEvolvedEv := .normal evC
      have hnrC : ¬ evC.Reconfig :=
        Whole.not_reconfig_of_below_nil (H := hostsOfConfig c₀ c₀.gateway4 [] [] [] ⟨[], [], none, none⟩) (ch := ipChoices) hbelC habvC
      have hrunD : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ ((pre ++ [evE]) ++ [evD])) { st0 with q := qRel } := by
        rw [← List.append_assoc]
        have hpreD : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ (pre ++ [evE])) { st0 with q := q' } := by
          simpa [List.append_assoc] using hrunInit1a
        exact .snoc hpreD
          ⟨(Whole.not_setsHost_of_above_nil habvC), qRel, (Whole.hostStep_iff hnrC).2 (by change Whole.Step ({ st0 with q := q' }.hostConfig c₀) _ _ _ _; rw [hhc1]; exact hstepC), rfl⟩
      obtain ⟨r', hrel_post⟩ := reasm_release_spec mem hhd.rCfg sSh'.reasm
        (q'Sh.reasm.filter (fun e => decide (e.1 ≠ hhd.k))) hhd.idx hhd.k hhd.heldInv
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
        cap_onTime_of_own_drop h576 ⟨hbelC, habvC⟩ hAtEvD
          (ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.shadowInv.sound k r0 hm) hrunD rfl howedRel hAtD)
      have hhd' : V6HeldEvolved c e4 e6 [] [] st.groups4 st.groups6 (withShadowSix s' e6) (withShadowQSix q' s'.host.six e6) := by
        have hEqQ : withShadowQSix q' s'.host.six e6 = q'Sh := by
          cases q'Sh; simp only [q', withShadowQSix, hSix', Whole.State.mk.injEq, true_and, and_true]
          exact (hq'6.trans hq0_6).symm
        rw [hShEq', hEqQ]; exact hhd
      refine ⟨pre ++ [evE], (fun h0 => absurd rfl h0), hAt1, hOn1, fun _ => ?_, (fun _ h0 => by cases h0)⟩
      exact ipNativeCapEvolvedRel_heldThen_v6 (st := { st0 with q := q' }) now h576
        atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq
        hrun1 hkept1 hnow1 (by rw [hnow_t, hclk]; exact Nat.le_max_left _ _)
        (by rw [hSix']; exact atSt.inv.sixLen) (by rw [hSix']; exact atSt.inv.sixValid)
        (by have hc : stackV6Cap s' = stackV6Cap s := by unfold stackV6Cap; rw [hLim']
            rw [hc, hSix']; exact atSt.inv.six)
        hhd'

end CapArriveV6

end StackGlue.Poll
