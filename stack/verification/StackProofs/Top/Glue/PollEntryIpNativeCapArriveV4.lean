import StackProofs.Top.Glue.PollEntryIpNativeCapArriveHeld
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedArriveV4
import StackProofs.Top.Glue.PollIpStaleDrops

/-!
High-MTU (`576..65535`) IPv4 packet arrival on `IpNativeCapEvolvedAt` with
empty static routes (`r4 = [] ∧ r6 = []`), reusing `v4_arrive_evolved` on the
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

section CapArriveV4

variable {R MB : Usize}

/-- A step by an event that sets neither the loopback setting nor the reassembly
timeout keeps them and the six. -/
private theorem cap_step_keeps {cfg : HostConfig} {q q' : Whole.State} {e : Whole.Ev}
    (step : Whole.Step cfg ipChoices q e q') (he : ¬ e.SetsHost) :
    q'.six = q.six ∧ q'.loopback = q.loopback ∧ q'.timeout4 = q.timeout4 ∧ q'.gateway4 = q.gateway4 :=
  ⟨Whole.step_six step,
    (Whole.step_loopback step).trans (by cases e <;> first | rfl | exact absurd trivial he),
    (Whole.step_timeout4 step).trans (by cases e <;> first | rfl | exact absurd trivial he),
    Whole.step_gateway4 step⟩

/-- A model state with the six, loopback setting, reassembly timeout and IPv4 default gateway of `st.q`
reads the host `st` reads. -/
private theorem cap_hostConfig_keep {c₀ : Config} {st : IpEvolvedState} {q : Whole.State}
    (six : q.six = st.q.six) (lb : q.loopback = st.q.loopback) (tm : q.timeout4 = st.q.timeout4)
    (gw : q.gateway4 = st.q.gateway4) :
    ({ st with q := q } : IpEvolvedState).hostConfig c₀ = st.hostConfig c₀ := by
  simp only [IpEvolvedState.hostConfig, IpEvolvedState.hosts, Whole.Hosts.now, six, lb, tm, gw]

/-- A run of the host's rules is one with any other six in place, the same all through the run. -/
private theorem runs_lift_six {cfg : HostConfig} {q q' : Whole.State} {log : List Whole.Ev}
    (runs : Machines.Rfc.Runs (· = q) (Whole.Step cfg ipChoices) log q') (six : Whole.Six) :
    Machines.Rfc.Runs (· = { q with six := six }) (Whole.Step cfg ipChoices) log { q' with six := six } := by
  induction runs with
  | nil start => subst start; exact .nil rfl
  | snoc _ step before => exact before.snoc (wholeStep_lift_six step six).2

private theorem cap_v4_outTooBig_prefix
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {t : Nat} {drops : List StackBoundary.Frame} {q0Sh : Whole.State}
    (atSt : IpNativeCapEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hRunsSh : Machines.Rfc.Runs (· = withShadowQSix st.q s.host.six e6)
      (Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices) (drops.map (.outTooBig t)) q0Sh) :
    let pre := (drops.map (Whole.Ev.outTooBig t)).map IpEvolvedEv.normal
    let q0 : Whole.State := { q0Sh with six := st.q.six }
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ pre) { st with q := q0 } ∧
    Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ pre) h ∧
    (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At t pre ∧
    (drops = [] → (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ pre) = s.host.now.val) ∧
    (drops ≠ [] → (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ pre) = max s.host.now.val t) := by
  intro pre q0
  have hRunsReal : Machines.Rfc.Runs (· = st.q) (Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices)
      (drops.map (.outTooBig t)) q0 := runs_lift_six hRunsSh st.q.six
  have hrunPre : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ pre) { st with q := q0 } := by
    have hstepN : ∀ (ws : List Whole.Ev) (q1 : Whole.State),
        (∀ e ∈ ws, ¬ e.Reconfig) → (∀ e ∈ ws, ¬ e.SetsHost) → (∀ e ∈ ws, e.readsIds4 = false) →
        Machines.Rfc.Runs (· = st.q) (Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices) ws q1 →
        Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ ws.map .normal) { st with q := q1 } := by
      intro ws q1 hnr hns hRd hr
      induction hr with
      | nil hi => subst hi; simpa using atSt.runs
      | @snoc wpre qa qb e hpre hs ih =>
        have hnr_pre : ∀ x ∈ wpre, ¬ x.Reconfig := fun x hx => hnr x (List.mem_append_left _ hx)
        have hns_pre : ∀ x ∈ wpre, ¬ x.SetsHost := fun x hx => hns x (List.mem_append_left _ hx)
        have hnr_e : ¬ e.Reconfig := hnr e (List.mem_append_right _ (by simp))
        have hkeep : qa.six = st.q.six ∧ qa.loopback = st.q.loopback ∧ qa.timeout4 = st.q.timeout4 ∧
            qa.gateway4 = st.q.gateway4 := by
          clear ih hs hnr_e hnr hns hnr_pre hRd
          induction hpre with
          | nil hi => subst hi; exact ⟨rfl, rfl, rfl, rfl⟩
          | @snoc _ _ _ e' _ hs0 ih0 =>
            obtain ⟨six, lb, tm, gw⟩ := ih0 (fun x hx => hns_pre x (List.mem_append_left _ hx))
            obtain ⟨six', lb', tm', gw'⟩ := cap_step_keeps hs0 (hns_pre e' (List.mem_append_right _ (List.mem_singleton_self _)))
            exact ⟨six'.trans six, lb'.trans lb, tm'.trans tm, gw'.trans gw⟩
        have hhcA : ({ st with q := qa } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 :=
          (cap_hostConfig_keep hkeep.1 hkeep.2.1 hkeep.2.2.1 hkeep.2.2.2).trans atSt.hostConfig_eq
        rw [List.map_append, List.map_singleton, ← List.append_assoc]
        exact (ih hnr_pre hns_pre fun x hx => hRd x (List.mem_append_left _ hx)).snoc (IpEvolvedStep.normal (hns e (List.mem_append_right _ (List.mem_singleton_self _))) qb hnr_e (by
          change Whole.Step (({ st with q := qa } : IpEvolvedState).hostConfig c₀) ipChoices qa e qb
          rw [hhcA]; exact hs) (hRd e (List.mem_append_right _ (List.mem_singleton_self _))))
    exact hstepN _ _ (fun ev hev => by obtain ⟨f, _, rfl⟩ := List.mem_map.mp hev; intro hr; cases hr)
      (fun ev hev => by obtain ⟨f, _, rfl⟩ := List.mem_map.mp hev; intro hr; cases hr)
      (fun ev hev => by obtain ⟨f, _, rfl⟩ := List.mem_map.mp hev; rfl) hRunsReal
  have hrunInitPre : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ pre) { st with q := q0 } :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrunPre
  have hsil : ∀ e ∈ pre, ipEvolvedBelow c₀ e = [] ∧ ipEvolvedAbove c₀ e = [] ∧
      ipEvolvedUp c₀ e = [] ∧ ipEvolvedDown c₀ e = [] := fun e he => by
    obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp he; obtain ⟨f, _, rfl⟩ := List.mem_map.mp hev; exact ⟨rfl, rfl, rfl, rfl⟩
  have hkeptPre : Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ pre) h := by
    refine ⟨⟨_, hrunInitPre⟩, ?_, ?_, ?_, ?_⟩
    · simpa [ipNativeEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append,
        List.flatMap_eq_nil_iff.mpr (fun e he => (hsil e he).1)] using atSt.kept.below
    · simpa [ipNativeEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append,
        List.flatMap_eq_nil_iff.mpr (fun e he => (hsil e he).2.1)] using atSt.kept.above
    · simpa [Machines.Rfc.madeUp, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append,
        List.flatMap_eq_nil_iff.mpr (fun e he => (hsil e he).2.2.1)] using atSt.kept.up
    · simpa [Machines.Rfc.madeDown, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append,
        List.flatMap_eq_nil_iff.mpr (fun e he => (hsil e he).2.2.2)] using atSt.kept.down
  have hAtPre : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At t pre := by
    intro e he te hte
    obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp he; obtain ⟨f, _, rfl⟩ := List.mem_map.mp hev
    change some t = some te at hte; injection hte with hte; exact hte.symm
  have hlat_nil : drops = [] → (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ pre) = s.host.now.val := fun hn => by
    subst hn; simp [pre, atSt.now_eq]
  have hlat_cons : drops ≠ [] → (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ pre) = max s.host.now.val t := by
    intro hne
    rw [IpLayerTop.latest_append, ← atSt.now_eq]
    have hpre_lat : ∀ ds : List StackBoundary.Frame, ds ≠ [] →
        (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest ((ds.map (Whole.Ev.outTooBig t)).map IpEvolvedEv.normal) = t := by
      intro ds; induction ds with
      | nil => intro h0; exact absurd rfl h0
      | cons d ds ih =>
        intro _
        cases ds with
        | nil => simp [Machines.Rfc.latest, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, ipEvolvedTime, Whole.whole]
        | cons d2 ds2 =>
          have hsub := ih (by simp)
          have hcat : (((d :: d2 :: ds2).map (Whole.Ev.outTooBig t)).map IpEvolvedEv.normal) =
              [.normal (.outTooBig t d)] ++ (((d2 :: ds2).map (Whole.Ev.outTooBig t)).map IpEvolvedEv.normal) := rfl
          rw [hcat, IpLayerTop.latest_append, latest_singleton_some _ _ t rfl, hsub, Nat.max_self]
    rw [hpre_lat drops hne]
  exact ⟨hrunPre, hkeptPre, hAtPre, hlat_nil, hlat_cons⟩

/-- Without IPv4 routes the IPv4 arrival does not set the clock. -/
private theorem cap_routes4_off {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hInvSh : IpEvolvedInv c e4 e6 [] [] g4 g6 (withShadowSix s e6) q) :
    (s.host.routes4_len != 0#usize) = false := by
  have hlen : ([] : List routes.Route4).length = s.host.routes4_len.val := by
    rw [← hInvSh.routes4Take]; unfold liveRoutes4
    dsimp only [withShadowSix, withSixLimIp, withSixLimHost]
    rw [List.length_take, s.host.routes4.property]; exact Nat.min_eq_left hInvSh.routes4Len
  have hv : s.host.routes4_len = 0#usize := UScalar.eq_of_val_eq hlen.symm
  simp [hv]

/-- High-MTU (`576..65535`) empty-route IPv4 packet arrival on `IpNativeCapEvolvedAt`. -/
theorem ipNativeCapEvolvedAt_arrive_v4_empty_of_ge_576
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (h576 : 576 ≤ c₀.mtu.val)
    (atSt : IpNativeCapEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 [] [] s l h st) :
    IpNativeCapEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) := by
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
  have hr4z := cap_routes4_off hInvSh
  have hDefEq : st.q.six.defaultRouter = (withShadowQSix st.q s.host.six e6).six.defaultRouter := by
    change Whole.Six.defaultRouter st.q.six = Whole.Six.defaultRouter (shadowQSixOf e6 s.host.six)
    unfold Whole.Six.defaultRouter; rw [atSt.inv.six.gateway, atSt.inv.six.router]; rfl
  have hShHc : ({ st with q := withShadowQSix st.q s.host.six e6 } : IpEvolvedState).hostConfig c₀ =
      hostOf c e4 e6 st.groups4 st.groups6 := by
    have h0 := IpEvolvedState.hostConfig_withSix c₀ { st with q := withShadowQSix st.q s.host.six e6 }
      st.q.six atSt.inv.six.held hDefEq
    exact h0.symm.trans atSt.hostConfig_eq
  obtain ⟨a, sSh', harr4⟩ := v4_arrive_evolved (st := { st with q := withShadowQSix st.q s.host.six e6 })
    (plain4 := (.inr rfl)) hShHc atSt.routes4Eq atSt.routes6Eq hInvSh atSt.v6_entries hunf hmtu0
    (Or.inl rfl) (Or.inl rfl) (routes4NoBcastTie_nil e4) (callNow now) t ht ht_lt link p
  obtain ⟨s', hv4Real, hSix', hLim', hShEq'⟩ :=
    sixLim_transport (f := fun s0 => v4.arrive mem s0 (callNow now) link p)
      (fun s0 x lim => v4_arrive_sixLim mem s0 (callNow now) link p x lim) harr4.run
  have harr : m.arrive s now (.Packet (.Ipv4 p link)) = ok (a, s') := by
    change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      mem s now (.Packet (.Ipv4 p link)) = ok (a, s')
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    rw [call_time_eq, bind_ok]; dsimp only; rw [hr4z]; simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    exact hv4Real
  have hInvFromSh : ∀ (qSh' : Whole.State),
      qSh'.six = shadowQSixOf e6 s.host.six →
      IpEvolvedInv c e4 e6 [] [] st.groups4 st.groups6 sSh' qSh' →
      IpNativeCapInv c e4 e6 [] [] st.groups4 st.groups6 s' { qSh' with six := st.q.six } := fun qSh' hq6 hi =>
    atSt.inv.of_shadowStep (s' := s') (qSh' := qSh') hSix' hLim' hq6 (hShEq'.symm ▸ hi.toNative)
  have hs'NowEq : s'.host.now = sSh'.host.now := congrArg (fun u => u.host.now) hShEq'
  refine ⟨a, s', harr, by cases a <;> trivial, ?_⟩
  rcases harr4.outcome with ⟨hs_eqSh, out, hstepSh, hout⟩ | hfp | ⟨hs'_eqSh, hdr, cast, hdp⟩
  · -- Case 1: Malformed or unaddressed/acquiring
    left
    have hs'_eq : s' = s := withShadowSix_eq_imp_eq (hShEq'.trans hs_eqSh) hSix' hLim'
    have hstep := (wholeStep_lift_six hstepSh st.q.six).2
    let ev1 : IpEvolvedEv := .normal (.recv4 (wire p.val) (castOf link) out)
    have hrun1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ [ev1]) st :=
      atSt.snoc_normal hstep (by intro hr; cases hr)
    have hrunInit1 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev1]) st :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun1
    have hAt1 : r.At t [ev1] := by intro x hx tx htx; have hxe := List.mem_singleton.mp hx; rw [hxe] at htx; cases htx
    have hnow1 : s.host.now.val = r.latest (l ++ [ev1]) := by
      rw [IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero, atSt.now_eq]
    rcases hout with ⟨rfl, rfl⟩ | ⟨u, rfl, hup_eq, hru, htr⟩
    · have hkept1 := ipNativeCap_kept_snoc (xs := .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer .Done)
        hrunInit1 atSt.kept
        (by simp [ipEvolvedBelow, Whole.whole, Machines.Rfc.ofSteps, ev1, tookBelow, answer, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
        (by simp [ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps, ev1, tookAbove, answer]) .nil .nil
      obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeCap_close_le (s' := s) (st' := st)
        atSt.runsInit (fun k r0 hm _ => atSt.inv.shadowInv.sound k r0 hm)
        atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun1 atSt.inv atSt.v6_entries hkept1
        (le_of_eq hnow1.symm) hAt1 (Or.inl ⟨atSt.aged, hnow1⟩)
      exact ⟨es', (fun _ => by rw [hs'_eq]; exact ⟨c, e4, e6, [], [], st'', atSt'⟩), hAt', hOn', (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩
    · have hkept1 := ipNativeCap_kept_snoc (xs := .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer (.Up u))
        hrunInit1 atSt.kept
        (by simp [ipEvolvedBelow, Whole.whole, Machines.Rfc.ofSteps, ev1, tookBelow, answer, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
        (by simp [ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps, ev1, tookAbove, answer])
        (by change List.Forall₂ _ [Told.record u] _; rw [show ipEvolvedUp c₀ ev1 = [.upward out] from hup_eq]; exact .cons (readUp4_to_reading u (.upward out) hru) .nil)
        .nil
      obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeCap_close_le (s' := s) (st' := st)
        atSt.runsInit (fun k r0 hm _ => atSt.inv.shadowInv.sound k r0 hm)
        atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun1 atSt.inv atSt.v6_entries hkept1
        (le_of_eq hnow1.symm) hAt1 (Or.inl ⟨atSt.aged, hnow1⟩)
      have hupward : ∃ up, u = .Upward up := by cases hu : u with | Upward up => exact ⟨up, rfl⟩ | ProbeDue _ _ => rw [hu] at hru; exact False.elim hru
      have herr_now : ∀ pr er, u = .Upward (.Error pr er) → min now.val (U64.max - 1) ≤ s.host.now.val := by
        intro pr er hu; rw [hu] at hru
        cases out with
        | none | transport _ _ => exact False.elim hru
        | error _ _ =>
          exfalso; rcases hstep.1 with ⟨_, hrec, _, _⟩ | ⟨_, hne⟩
          · exact hrec
          · cases hne
      refine ⟨es', (fun _ => by rw [hs'_eq]; exact ⟨c, e4, e6, [], [], st'', atSt'⟩), hAt', hOn', (fun h0 => by cases h0), fun x hx why hbu => ?_⟩
      injection hx with hx; subst hx
      rw [hs'_eq]
      obtain ⟨s'', es2, hrf, _, hrel', hAt2, hOn2⟩ := ipNativeCapEvolvedRel_refused_v4 (plain4 := (.inr rfl)) now h576 u atSt' htr herr_now hupward why hbu
      exact ⟨s'', es2, hrf, hrel', hAt2, hOn2⟩
  · -- Case 2: Fragment handled by `v4_fragment_evolved`
    left
    obtain ⟨s1Sh, q0Sh, pre, hpre, hinv1Sh, hinv6_1, _, _, _, hfrag⟩ := hfp.after_pre
    replace hpre := hpre.run
    let st0 : IpEvolvedState := { st with q := { q0Sh with six := st.q.six } }
    have hpre_facts : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ pre) st0 ∧
        Kept r RfcFormIpReading.ipReading (l ++ pre) h ∧ r.At t pre ∧
        s1Sh.host.now.val = r.latest (l ++ pre) ∧ (q0Sh.aged = s1Sh.host.now.val ∨ s1Sh.host.now.val = t) ∧
        q0Sh.six = (withShadowQSix st.q s.host.six e6).six := by
      have hrunsN := hpre.runs
      obtain ⟨hq0_6, hrunsReal⟩ := ipNativeEvolvedRuns_lift_six
        (fun e member => IpEvolvedEv.preservesSix_of_time_some (hpre.quiet e member).2.2.2.2)
        atSt.inv.six.held hDefEq hrunsN
      have hrunP : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
          (l ++ pre) st0 := runs_then atSt.runs hrunsReal
      obtain ⟨hkeptP, hAtP, hlatP⟩ := SilentRun.log (r := r) hpre rfl rfl rfl rfl rfl
        ⟨_, runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrunP⟩
        atSt.kept (by rw [← atSt.now_eq, hclk]; exact Nat.le_max_right _ _)
      refine ⟨hrunP, hkeptP, hAtP, ?_, ?_, hq0_6⟩
      · by_cases none_ : pre = []
        · rw [(hpre.none_ended none_).1, none_, List.append_nil]; exact atSt.now_eq
        · rw [hpre.now_eq none_, hlatP none_]
      · by_cases none_ : pre = []
        · rw [(hpre.none_ended none_).1, (hpre.none_ended none_).2]; exact .inl atSt.aged
        · exact .inr (hpre.now_eq none_)
    obtain ⟨hrunPre, hkeptPre, hAtPre, hnowPre, hagedPre, hq0_6⟩ := hpre_facts
    have hlb0 : q0Sh.loopback = st.q.loopback := hinv1Sh.loopback.trans hInvSh.loopback.symm
    have hto0 : q0Sh.timeout4 = st.q.timeout4 := hinv1Sh.timeout4.trans hInvSh.timeout4.symm
    have hgw0 : q0Sh.gateway4 = st.q.gateway4 := hinv1Sh.gateway4.trans hInvSh.gateway4.symm
    have hhc0 : st0.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 :=
      (cap_hostConfig_keep (st := st) (q := st0.q) rfl hlb0 hto0 hgw0).trans atSt.hostConfig_eq
    rcases hfrag with ⟨rfl, hs1_eqSh, hstepDSh⟩ | ⟨rfl, hnow_tSh, q1Sh, hstep1Sh, hrest⟩ |
        ⟨rfl, hnow_tSh, q1Sh, hstep1Sh, ⟨hhd⟩, hinv6_q1, _, _, _, _⟩ |
        ⟨rfl, hnow_tSh, ev1, q'Sh, hev1, hstep_ovSh, hinv'Sh, hinv6', _, _, _, _⟩
    · -- Subcase 2a: Dropped fragment
      have hstepD := (wholeStep_lift_six hstepDSh st.q.six).2
      let evD : IpEvolvedEv := .normal (.recv4 (wire p.val) (castOf link) .none)
      have hrun1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ (pre ++ [evD])) st0 := by
        rw [← List.append_assoc]; exact .snoc hrunPre (IpEvolvedStep.normal id st0.q (by intro hr; cases hr) (by change Whole.Step (st0.hostConfig c₀) _ _ _ _; rw [hhc0]; exact hstepD))
      have hrunInit1 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ (pre ++ [evD])) st0 :=
        runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun1
      have hkept1 : Kept r RfcFormIpReading.ipReading (l ++ (pre ++ [evD])) (h ++ .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer .Done) := by
        rw [← List.append_assoc] at hrunInit1 ⊢
        exact ipNativeCap_kept_snoc hrunInit1 hkeptPre
          (by simp [ipEvolvedBelow, Whole.whole, Machines.Rfc.ofSteps, evD, tookBelow, answer, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
          (by simp [ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps, evD, tookAbove, answer]) .nil .nil
      have hAt1 : r.At t (pre ++ [evD]) := by
        intro x hx tx htx; rcases List.mem_append.mp hx with hx | hx
        · exact hAtPre x hx tx htx
        · have hxe := List.mem_singleton.mp hx; rw [hxe] at htx; cases htx
      have hnow1 : s'.host.now.val = r.latest (l ++ (pre ++ [evD])) := by
        rw [hs'NowEq, hs1_eqSh, ← List.append_assoc, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero, hnowPre]
      have hInvCap1 : IpNativeCapInv c e4 e6 [] [] st.groups4 st.groups6 s' st0.q :=
        hInvFromSh q0Sh hq0_6 (hs1_eqSh.symm ▸ hinv1Sh)
      have hsync1 : (st0.q.aged = s'.host.now.val ∧ s'.host.now.val = r.latest (l ++ (pre ++ [evD]))) ∨ s'.host.now.val = t := by
        rcases hagedPre with hag | hnt
        · left; exact ⟨by rw [hs'NowEq, hs1_eqSh]; exact hag, hnow1⟩
        · right; rw [hs'NowEq, hs1_eqSh]; exact hnt
      obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeCap_close_le (s' := s') (st' := st0)
        atSt.runsInit (fun k r0 hm _ => atSt.inv.shadowInv.sound k r0 hm)
        atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun1 hInvCap1 hinv6_1 hkept1
        (le_of_eq hnow1.symm) hAt1 hsync1
      exact ⟨es', (fun _ => ⟨c, e4, e6, [], [], st'', atSt'⟩), hAt', hOn', (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩
    · -- Subcase 2b: Placed fragment (`.frag4` + optional silent post-step)
      obtain ⟨ev1, hev1⟩ : ∃ ev1 : Whole.Ev, ev1 = .frag4 t (wire p.val) (castOf link) := ⟨_, rfl⟩
      rw [← hev1] at hstep1Sh
      obtain ⟨hbel1, habv1, hup1, hdwn1, htm1, hnr1, hns1⟩ :=
        fragment4_reads (H := .fixed (hostOf c e4 e6 st.groups4 st.groups6)) (ch := ipChoices) (.inl hev1)
      obtain ⟨hq1_6, hstep1⟩ := wholeStep_lift_six hstep1Sh st.q.six
      let q1 : Whole.State := { q1Sh with six := st.q.six }
      have hrun1a : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) ((l ++ pre) ++ [.normal ev1]) { st0 with q := q1 } :=
        .snoc hrunPre (IpEvolvedStep.normal hns1 q1 hnr1 (by change Whole.Step (st0.hostConfig c₀) _ _ _ _; rw [hhc0]; exact hstep1))
      have hrunInit1a : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ ((l ++ pre) ++ [.normal ev1]) { st0 with q := q1 } :=
        runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun1a
      have hkept1a : Kept r RfcFormIpReading.ipReading ((l ++ pre) ++ [.normal ev1]) (h ++ .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer .Done) :=
        ipNativeCap_kept_snoc hrunInit1a hkeptPre
          (by rw [ipEvolvedBelow_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), hbel1]; simp [tookBelow, answer, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
          (by rw [ipEvolvedAbove_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), habv1]; simp [tookAbove, answer])
          (by rw [ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), hup1]; exact .nil)
          (by rw [ipEvolvedDown_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), hdwn1]; exact .nil)
      have htm1' : ipEvolvedTime c₀ (.normal ev1) = some t := by
        rw [ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl)]; exact htm1
      have hnow_t : s'.host.now.val = t := by rw [hs'NowEq]; exact hnow_tSh
      have hnow1a : s'.host.now.val = r.latest ((l ++ pre) ++ [.normal ev1]) := by
        rw [IpLayerTop.latest_append, latest_singleton_some r (.normal ev1) t (by simpa [r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps] using htm1'), ← hnowPre, hnow_t]
        have : s1Sh.host.now.val ≤ t := by
          rw [hnowPre]; dsimp only [r]; rw [ipNativeEvolvedRfc_eq_evolved]
          exact ipEvolved_latest_le_of_at (by rw [← ipNativeEvolvedRfc_eq_evolved, ← atSt.now_eq, hclk]; exact Nat.le_max_right _ _)
            (by rw [← ipNativeEvolvedRfc_eq_evolved]; exact hAtPre)
        omega
      have hAt1a : r.At t (pre ++ [.normal ev1]) := by
        intro x hx tx htx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hAtPre x hx tx htx
        · change ipEvolvedTime c₀ (.normal ev1) = some tx at htx; rw [htm1'] at htx; injection htx with htx; exact htx.symm
      rcases hrest with ⟨hinv'Sh, hinv6', _, _, _, _⟩ | ⟨drops, left, ev2, sg4, q2Sh, hmade, hsil, _, _, _⟩
      · have hrun1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ (pre ++ [.normal ev1])) { st0 with q := q1 } := by
          simpa [List.append_assoc] using hrun1a
        have hInvCap1 : IpNativeCapInv c e4 e6 [] [] st.groups4 st.groups6 s' q1 :=
          hInvFromSh q1Sh (hq1_6.trans hq0_6) hinv'Sh
        obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeCap_close_le (s' := s') (st' := { st0 with q := q1 })
          atSt.runsInit (fun k r0 hm _ => atSt.inv.shadowInv.sound k r0 hm)
          atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun1 hInvCap1 hinv6'
          (by simpa [List.append_assoc] using hkept1a) (le_of_eq (by simpa [List.append_assoc] using hnow1a.symm)) hAt1a (Or.inr hnow_t)
        exact ⟨es', (fun _ => ⟨c, e4, e6, [], [], st'', atSt'⟩), hAt', hOn', (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩
      · have hsg4None : sg4 = none := by
          cases hsg : sg4 with
          | none => rfl
          | some gw =>
            exfalso; obtain ⟨_, _, hmem, _⟩ := hsil.route_ok gw hsg; cases hmem
        subst hsg4None
        have hk := cap_step_keeps hstep1Sh hns1
        have hhc1 : ({ st0 with q := q1 } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 :=
          (cap_hostConfig_keep (st := st) (q := q1) rfl (hk.2.1.trans hlb0) (hk.2.2.1.trans hto0) (hk.2.2.2.trans hgw0)).trans atSt.hostConfig_eq
        obtain ⟨es2, hrunD, hbelD, habvD, hupD, hdwnD, htmD⟩ :=
          evolved_drops (st := { st0 with q := q1 }) hhc1 (runs_lift_six (hmade.run t) st.q.six)
        have hrunDa := runs_append_list hrun1a hrunD
        have hkeptDa : Kept r RfcFormIpReading.ipReading (((l ++ pre) ++ [.normal ev1]) ++ es2)
            (h ++ .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer .Done) := by
          have := kept_native_evolved_append (xs := []) (h := h ++ .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer .Done)
            (runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrunDa) hkept1a (by simpa [tookBelow] using hbelD) (by simpa [tookAbove] using habvD)
            (by rw [hupD]; exact .nil) (by rw [hdwnD]; exact .nil)
          rwa [List.append_nil] at this
        obtain ⟨hq2_6, hstep2⟩ := wholeStep_lift_six (by simpa [hostConfigWithStatic] using hsil.step) st.q.six
        let q2 : Whole.State := { q2Sh with six := st.q.six }
        let ev2E : IpEvolvedEv := .normal ev2
        have hrun2a : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
            ((((l ++ pre) ++ [.normal ev1]) ++ es2) ++ [ev2E]) { st0 with q := q2 } :=
          .snoc hrunDa (IpEvolvedStep.normal (Whole.not_setsHost_of_above_nil hsil.above_nil) q2 hsil.not_reconfig (by
            change Whole.Step ({ st0 with q := { q1 with owed := left } }.hostConfig c₀) ipChoices { q1 with owed := left } ev2 q2
            rw [show ({ st0 with q := { q1 with owed := left } } : IpEvolvedState).hostConfig c₀ =
              hostOf c e4 e6 st.groups4 st.groups6 from hhc1]; exact hstep2)
            (Whole.readsIds4_of_silent hsil.above_nil hsil.down_nil))
        have hrunInit2a : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ ((((l ++ pre) ++ [.normal ev1]) ++ es2) ++ [ev2E]) { st0 with q := q2 } :=
          runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun2a
        have hbel2 : ipEvolvedBelow c₀ ev2E = [] := by rw [ipEvolvedBelow_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ (Or.inl rfl)]; exact hsil.below_nil
        have habv2 : ipEvolvedAbove c₀ ev2E = [] := by rw [ipEvolvedAbove_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ (Or.inl rfl)]; exact hsil.above_nil
        have hup2 : ipEvolvedUp c₀ ev2E = [] := by rw [ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ (Or.inl rfl)]; exact hsil.up_nil
        have hdwn2 : ipEvolvedDown c₀ ev2E = [] := by rw [ipEvolvedDown_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ (Or.inl rfl)]; exact hsil.down_nil
        have htm2_opt : ipEvolvedTime c₀ ev2E = none ∨ ipEvolvedTime c₀ ev2E = some t := by
          rw [ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ (Or.inl rfl)]
          exact hsil.time_ok.imp (·.1) id
        have hkept2 : Kept r RfcFormIpReading.ipReading (l ++ (pre ++ ([.normal ev1] ++ es2 ++ [ev2E])))
            (h ++ .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer .Done) := by
          have := ipNativeCap_kept_snoc (xs := []) hrunInit2a hkeptDa
            (by simpa [tookBelow] using hbel2) (by simpa [tookAbove] using habv2)
            (by simp [ups, hup2]) (by simp [downs, hdwn2])
          simpa [List.append_assoc] using this
        have hAt2 : r.At t (pre ++ ([.normal ev1] ++ es2 ++ [ev2E])) := by
          intro x hx tx htx; simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | (rfl | hx) | rfl
          · exact hAtPre x hx tx htx
          · change ipEvolvedTime c₀ (.normal ev1) = some tx at htx; rw [htm1'] at htx; injection htx with htx; exact htx.symm
          · change ipEvolvedTime c₀ x = some tx at htx; rw [htmD x hx] at htx; injection htx with htx; exact htx.symm
          · change ipEvolvedTime c₀ ev2E = some tx at htx
            rcases htm2_opt with htn | hts
            · rw [htn] at htx; cases htx
            · rw [hts] at htx; injection htx with htx; exact htx.symm
        have hnow2 : r.latest (l ++ (pre ++ ([.normal ev1] ++ es2 ++ [ev2E]))) ≤ s'.host.now.val := by
          rw [hnow_t]; dsimp only [r]; rw [ipNativeEvolvedRfc_eq_evolved]
          exact ipEvolved_latest_le_of_at (by rw [← ipNativeEvolvedRfc_eq_evolved, ← atSt.now_eq, hclk]; exact Nat.le_max_right _ _)
            (by rw [← ipNativeEvolvedRfc_eq_evolved]; exact hAt2)
        have hInvCap2 : IpNativeCapInv c e4 e6 [] [] st.groups4 st.groups6 s' q2 :=
          hInvFromSh q2Sh ((hq2_6.trans hq1_6).trans hq0_6) hsil.inv
        obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeCap_close_le (s' := s') (st' := { st0 with q := q2 })
          atSt.runsInit (fun k r0 hm _ => atSt.inv.shadowInv.sound k r0 hm)
          atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq
          (by simpa [List.append_assoc] using hrun2a) hInvCap2 hsil.v6_entries hkept2
          hnow2 hAt2 (Or.inr hnow_t)
        exact ⟨es', (fun _ => ⟨c, e4, e6, [], [], st'', atSt'⟩), hAt', hOn', (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩
    · -- Subcase 2c: Completed IPv4 reassembly (`a = .Held`)
      obtain ⟨ev1, hev1⟩ : ∃ ev1 : Whole.Ev, ev1 = .frag4 t (wire p.val) (castOf link) := ⟨_, rfl⟩
      rw [← hev1] at hstep1Sh
      obtain ⟨hbel1, habv1, hup1, hdwn1, htm1, hnr1, hns1⟩ :=
        fragment4_reads (H := .fixed (hostOf c e4 e6 st.groups4 st.groups6)) (ch := ipChoices) (.inl hev1)
      obtain ⟨_, hstep1⟩ := wholeStep_lift_six hstep1Sh st.q.six
      let q1 : Whole.State := { q1Sh with six := st.q.six }
      have hrun1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ (pre ++ [.normal ev1])) { st0 with q := q1 } := by
        rw [← List.append_assoc]
        exact .snoc hrunPre (IpEvolvedStep.normal hns1 q1 hnr1 (by change Whole.Step (st0.hostConfig c₀) _ _ _ _; rw [hhc0]; exact hstep1))
      have hrunInit1 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ (pre ++ [.normal ev1])) { st0 with q := q1 } :=
        runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun1
      have hkept1 : Kept r RfcFormIpReading.ipReading (l ++ (pre ++ [.normal ev1])) (h ++ [.below (.Packet (.Ipv4 p link))]) := by
        rw [← List.append_assoc] at hrunInit1 ⊢
        exact ipNativeCap_kept_snoc (xs := [.below (.Packet (.Ipv4 p link))]) hrunInit1 hkeptPre
          (by rw [ipEvolvedBelow_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), hbel1]; simp [tookBelow, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
          (by rw [ipEvolvedAbove_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), habv1]; simp [tookAbove])
          (by rw [ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), hup1]; exact .nil)
          (by rw [ipEvolvedDown_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), hdwn1]; exact .nil)
      have htm1' : ipEvolvedTime c₀ (.normal ev1) = some t := by
        rw [ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl)]; exact htm1
      have hAt1 : r.At t (pre ++ [.normal ev1]) := by
        intro x hx tx htx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hAtPre x hx tx htx
        · change ipEvolvedTime c₀ (.normal ev1) = some tx at htx; rw [htm1'] at htx; injection htx with htx; exact htx.symm
      have hnow_t : s'.host.now.val = t := by rw [hs'NowEq]; exact hnow_tSh
      have hnow1 : s'.host.now.val = r.latest (l ++ (pre ++ [.normal ev1])) := by
        rw [← List.append_assoc, IpLayerTop.latest_append, latest_singleton_some r (.normal ev1) t (by simpa [r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps] using htm1'), ← hnowPre, hnow_t]
        have : s1Sh.host.now.val ≤ t := by
          rw [hnowPre]; dsimp only [r]; rw [ipNativeEvolvedRfc_eq_evolved]
          exact ipEvolved_latest_le_of_at (by rw [← ipNativeEvolvedRfc_eq_evolved, ← atSt.now_eq, hclk]; exact Nat.le_max_right _ _)
            (by rw [← ipNativeEvolvedRfc_eq_evolved]; exact hAtPre)
        omega
      let qRel : Whole.State := { q1 with reasm := q1.reasm.filter (fun e => decide (e.1 ≠ hhd.k)), held := none }
      obtain ⟨evC, hstepCSh, hbelC, habvC, silent, htmC⟩ : ∃ evC : Whole.Ev,
          Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices q1Sh evC { q1Sh with reasm := q1Sh.reasm.filter (fun e => decide (e.1 ≠ hhd.k)), held := none } ∧
          ipEvolvedBelow c₀ (.normal evC) = [] ∧ ipEvolvedAbove c₀ (.normal evC) = [] ∧ evC.readsIds4 = false ∧
          (ipEvolvedTime c₀ (.normal evC) = none ∨ ipEvolvedTime c₀ (.normal evC) = some t) := by
        rcases hhd.outcome with ⟨hpne, _, hrecv, pr, d, rfl, _⟩ | ⟨hp1, hia, _, hri, ⟨pr, e, rfl, _⟩, hans⟩
        · exact ⟨.completeReasm4 hhd.k (wire hhd.unit.val) (castOf hhd.cast) (.transport pr d),
            ⟨hhd.r, hhd.n, hhd.z, hhd.body, hhd.code, hhd.memQ, hhd.kV4, hhd.finished, hhd.fitLimit, hhd.reasmBody,
              hhd.reasmEcn, hhd.fullEq, hhd.linkEq, hrecv, (fun h => hpne h.1), by simp [hhd.heldEq]⟩,
            rfl, rfl, rfl, Or.inl rfl⟩
        · obtain ⟨act, ha⟩ := hans t q1Sh.paths
          exact ⟨.completeReasmIcmp4 t hhd.k (wire hhd.unit.val) (castOf hhd.cast) (.error pr e) act [],
            ⟨hhd.r, hhd.n, hhd.z, hhd.body, hhd.code, hhd.memQ, hhd.kV4, hhd.finished, hhd.fitLimit, hhd.reasmBody,
              hhd.reasmEcn, hhd.fullEq, hhd.linkEq, hp1, hia.1, hri, q1Sh.paths, q1Sh.owed, ha, IpLayerRedirect.rerouted_refl _ _ _,
              by simp [hhd.heldEq, RfcFormIpReading.ipHostChoices]⟩,
            rfl, rfl, rfl, Or.inr rfl⟩
      obtain ⟨_, hstepC⟩ := wholeStep_lift_six hstepCSh st.q.six
      let evD : IpEvolvedEv := .normal evC
      have hnrC : ¬ evC.Reconfig := Whole.not_reconfig_of_below_nil (H := hostsOfConfig c₀ c₀.gateway4 [] [] [] ⟨[], [], none, none⟩) (ch := ipChoices) hbelC habvC
      have hrunD : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ ((pre ++ [.normal ev1]) ++ [evD])) { st0 with q := qRel } := by
        rw [← List.append_assoc]
        have hk := cap_step_keeps hstep1Sh hns1
        have hhcQ1 : ({ st0 with q := q1 } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 :=
          (cap_hostConfig_keep (st := st) (q := q1) rfl (hk.2.1.trans hlb0) (hk.2.2.1.trans hto0) (hk.2.2.2.trans hgw0)).trans atSt.hostConfig_eq
        exact .snoc (hrunInit1 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ (pre ++ [.normal ev1])) { st0 with q := q1 })
          (IpEvolvedStep.normal (Whole.not_setsHost_of_above_nil (H := hostsOfConfig c₀ c₀.gateway4 [] [] [] ⟨[], [], none, none⟩) (ch := ipChoices) habvC) qRel hnrC (by change Whole.Step ({ st0 with q := q1 }.hostConfig c₀) _ _ _ _; rw [hhcQ1]; exact hstepC))
      obtain ⟨_, _, _, hinvRel0, _, hsame0, _⟩ := v4_held_evolved_release (plain4 := (.inr rfl)) hhd now none
      have howedRel : ∀ f ∈ qRel.owed, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0 := fun f hf => by
        rw [← hmtu0]; have full := hinvRel0.owedWire f (by simpa [(hsame0 (Or.inl rfl)).2] using hf); exact ⟨full.1, full.2.1⟩
      have hAtEvD : r.At t [evD] := fun x hx tx htx => by
        have hxe := List.mem_singleton.mp hx; rw [hxe] at htx; change ipEvolvedTime c₀ evD = some tx at htx
        rcases htmC with htn | hts
        · rw [htn] at htx; cases htx
        · rw [hts] at htx; injection htx with htx; exact htx.symm
      have hAtD : r.At t ((pre ++ [.normal ev1]) ++ [evD]) := by
        intro x hx tx htx; rcases List.mem_append.mp hx with hx | hx
        · exact hAt1 x hx tx htx
        · exact hAtEvD x hx tx htx
      have hOn1 : OnTime r l (pre ++ [.normal ev1]) t t :=
        cap_onTime_of_own_drop ⟨hbelC, habvC⟩ hAtEvD
          (ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.shadowInv.sound k r0 hm) hrunD rfl howedRel hAtD)
      have hhd' : V4HeldEvolved c e4 e6 [] [] st.groups4 st.groups6 (withShadowSix s' e6) (withShadowQSix q1 s'.host.six e6) := by
        have hq1ShEq : q1Sh.six = (withShadowQSix st.q s.host.six e6).six :=
          (Whole.step_six hstep1Sh).trans hq0_6
        have hEqQ : withShadowQSix q1 s'.host.six e6 = q1Sh := by
          cases q1Sh; simp only [q1, withShadowQSix, hSix']; simp only [Whole.State.mk.injEq, true_and, and_true]; exact hq1ShEq.symm
        rw [hShEq', hEqQ]; exact hhd
      refine ⟨pre ++ [.normal ev1], (fun h0 => absurd rfl h0), hAt1, hOn1, fun _ => ?_, (fun _ h0 => by cases h0)⟩
      exact ipNativeCapEvolvedRel_heldThen_v4 (plain4 := (.inr rfl)) (st := { st0 with q := q1 }) now h576
        atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq
        hrun1 hinv6_q1 hkept1 hnow1 (by rw [hnow_t, hclk]; exact Nat.le_max_left _ _)
        (by rw [hSix']; exact atSt.inv.sixLen) (by rw [hSix']; exact atSt.inv.sixValid)
        (by have hc : stackV6Cap s' = stackV6Cap s := by unfold stackV6Cap; rw [hLim']
            rw [hc, hSix']; exact atSt.inv.six)
        hhd'
    · -- Subcase 2d: Dropped for an overlap or at a full table
      obtain ⟨hbel1, habv1, hup1, hdwn1, htm1, hnr1, hns1⟩ :=
        fragment4_reads (H := .fixed (hostOf c e4 e6 st.groups4 st.groups6)) (ch := ipChoices) (.inr hev1)
      have htm1' : ipEvolvedTime c₀ (.normal ev1) = some t := by
        rw [ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl)]; exact htm1
      obtain ⟨hq'_6, hstep_ov⟩ := wholeStep_lift_six hstep_ovSh st.q.six
      let q' : Whole.State := { q'Sh with six := st.q.six }
      have hrun1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ (pre ++ [.normal ev1])) { st0 with q := q' } := by
        rw [← List.append_assoc]; exact .snoc hrunPre (IpEvolvedStep.normal hns1 q' hnr1 (by change Whole.Step (st0.hostConfig c₀) _ _ _ _; rw [hhc0]; exact hstep_ov))
      have hrunInit1 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ (pre ++ [.normal ev1])) { st0 with q := q' } :=
        runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun1
      have hkept1 : Kept r RfcFormIpReading.ipReading (l ++ (pre ++ [.normal ev1])) (h ++ .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer .Done) := by
        rw [← List.append_assoc] at hrunInit1 ⊢
        exact ipNativeCap_kept_snoc hrunInit1 hkeptPre
          (by rw [ipEvolvedBelow_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), hbel1]; simp [tookBelow, answer, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
          (by rw [ipEvolvedAbove_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), habv1]; simp [tookAbove, answer])
          (by rw [ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), hup1]; exact .nil)
          (by rw [ipEvolvedDown_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), hdwn1]; exact .nil)
      have hAt1 : r.At t (pre ++ [.normal ev1]) := by
        intro x hx tx htx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl; exact hAtPre x hx tx htx
        change ipEvolvedTime c₀ (.normal ev1) = some tx at htx; rw [htm1'] at htx; injection htx with htx; exact htx.symm
      have hnow_t : s'.host.now.val = t := by rw [hs'NowEq]; exact hnow_tSh
      have hnow1 : s'.host.now.val = r.latest (l ++ (pre ++ [.normal ev1])) := by
        rw [← List.append_assoc, IpLayerTop.latest_append, latest_singleton_some r (.normal ev1) t htm1', ← hnowPre, hnow_t]
        have : s1Sh.host.now.val ≤ t := by
          rw [hnowPre]; dsimp only [r]; rw [ipNativeEvolvedRfc_eq_evolved]
          exact ipEvolved_latest_le_of_at (by rw [← ipNativeEvolvedRfc_eq_evolved, ← atSt.now_eq, hclk]; exact Nat.le_max_right _ _)
            (by rw [← ipNativeEvolvedRfc_eq_evolved]; exact hAtPre)
        omega
      have hInvCap' : IpNativeCapInv c e4 e6 [] [] st.groups4 st.groups6 s' q' :=
        hInvFromSh q'Sh (hq'_6.trans hq0_6) hinv'Sh
      obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeCap_close_le (s' := s') (st' := { st0 with q := q' })
        atSt.runsInit (fun k r0 hm _ => atSt.inv.shadowInv.sound k r0 hm)
        atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun1 hInvCap' hinv6' hkept1
        (le_of_eq hnow1.symm) hAt1 (Or.inr hnow_t)
      exact ⟨es', (fun _ => ⟨c, e4, e6, [], [], st'', atSt'⟩), hAt', hOn', (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩
  · -- Case 3: Whole datagram handled by `v4_deliver_evolved`
    obtain ⟨drops, q0Sh, hrunsD, hq0_eq, hcase⟩ := hdp.outcome
    let pre := (drops.map (Whole.Ev.outTooBig t)).map IpEvolvedEv.normal
    let q0 : Whole.State := { q0Sh with six := st.q.six }
    have hq0_6 : q0Sh.six = (withShadowQSix st.q s.host.six e6).six := by rw [hq0_eq]
    obtain ⟨hrunPre, hkeptPre, hAtPre, hlatNil, hlatCons⟩ := cap_v4_outTooBig_prefix atSt hrunsD
    have hhc0 : ({ st with q := q0 } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 :=
      (cap_hostConfig_keep (st := st) (q := q0) rfl (by show q0Sh.loopback = st.q.loopback; rw [hq0_eq]; rfl) (by show q0Sh.timeout4 = st.q.timeout4; rw [hq0_eq]; rfl)
        (by show q0Sh.gateway4 = st.q.gateway4; rw [hq0_eq]; rfl)).trans atSt.hostConfig_eq
    have hinv6_0 : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) q0.reasm := by
      have hqr : q0Sh.reasm = st.q.reasm := congrArg (·.reasm) hq0_eq
      exact hqr.symm ▸ atSt.v6_entries
    rcases hcase with ⟨sg4, ev, q1Sh, hs⟩ | hl
    · left
      have hsg4None : sg4 = none := by
        cases hsg : sg4 with
        | none => rfl
        | some gw => exfalso; obtain ⟨_, _, hmem, _⟩ := hs.route_ok gw hsg; cases hmem
      subst hsg4None
      obtain ⟨hq1_6, hstepE⟩ := wholeStep_lift_six (by simpa [hostConfigWithStatic] using hs.step) st.q.six
      let q1 : Whole.State := { q1Sh with six := st.q.six }
      let evE : IpEvolvedEv := .normal ev
      have hrun1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ (pre ++ [evE])) { st with q := q1 } := by
        rw [← List.append_assoc]
        exact .snoc hrunPre (IpEvolvedStep.normal (Whole.not_setsHost_of_above_nil hs.above) q1 hs.not_reconfig (by change Whole.Step ({ st with q := q0 }.hostConfig c₀) _ _ _ _; rw [hhc0]; exact hstepE)
          (Whole.readsIds4_of_silent hs.above hs.down))
      have hrunInit1 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ (pre ++ [evE])) { st with q := q1 } :=
        runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun1
      have hbelE : ipEvolvedBelow c₀ evE = [.input (.ipv4 (wire p.val) (castOf link))] := by
        rw [ipEvolvedBelow_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ (Or.inl rfl)]; exact hs.below
      have habvE : ipEvolvedAbove c₀ evE = [] := by
        rw [ipEvolvedAbove_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ (Or.inl rfl)]; exact hs.above
      have hdwnE : ipEvolvedDown c₀ evE = [] := by
        rw [ipEvolvedDown_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ (Or.inl rfl)]; exact hs.down
      have htm_e : ipEvolvedTime c₀ evE = (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ipChoices).time ev :=
        ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ (Or.inl rfl)
      have hAt1 : r.At t (pre ++ [evE]) := by
        intro x hx tx htx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hAtPre x hx tx htx
        · change ipEvolvedTime c₀ evE = some tx at htx; rw [htm_e] at htx
          rcases hs.time with ⟨htn, _, _, _, _⟩ | ⟨hts, _⟩
          · rw [htn] at htx; cases htx
          · rw [hts] at htx; injection htx with htx; exact htx.symm
      have hnow1 : s'.host.now.val = r.latest (l ++ (pre ++ [evE])) ∧ (q1.aged = s'.host.now.val ∨ s'.host.now.val = t) := by
        rcases hs.time with ⟨htn, hnw, _, hdn, hq1ag⟩ | ⟨hts, hnw⟩
        · have hs'Now : s'.host.now = s.host.now := by
            have h1 : sSh'.host.now = s.host.now := by rw [hs'_eqSh]; exact hnw
            exact hs'NowEq.trans h1
          refine ⟨?_, Or.inl (by change q1Sh.aged = _; rw [hq1ag, hs'Now]; exact atSt.aged)⟩
          rw [← List.append_assoc, IpLayerTop.latest_append,
              latest_singleton_none r evE (by change ipEvolvedTime c₀ evE = none; rw [htm_e, htn]),
              Nat.max_zero, hlatNil hdn, hs'Now]
        · have hnw_t : s'.host.now.val = t := by
            have h1 : sSh'.host.now.val = max (min (callNow now).val (U64.max - 1)) s.host.now.val := by
              rw [hs'_eqSh]; exact hnw
            rw [hs'NowEq, h1, ht]; simp [callNow_val]
          have hlat_le : r.latest (l ++ pre) ≤ t := by
            by_cases hdn : drops = []
            · rw [hlatNil hdn, hclk]; exact Nat.le_max_right _ _
            · rw [hlatCons hdn, hclk]; omega
          refine ⟨?_, Or.inr hnw_t⟩
          rw [← List.append_assoc, IpLayerTop.latest_append,
              latest_singleton_some r evE t (by change ipEvolvedTime c₀ evE = some t; rw [htm_e, hts]), hnw_t]
          omega
      have hInvCap1 : IpNativeCapInv c e4 e6 [] [] st.groups4 st.groups6 s' q1 :=
        hInvFromSh q1Sh (hq1_6.trans hq0_6) (hs'_eqSh.symm ▸ hs.inv)
      have hinv6' : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) q1.reasm := by
        change ReasmV6Inv _ q1Sh.reasm; rw [hs.reasm_eq]; exact atSt.v6_entries
      have hsync1 : (q1.aged = s'.host.now.val ∧ s'.host.now.val = r.latest (l ++ (pre ++ [evE]))) ∨ s'.host.now.val = t :=
        hnow1.2.elim (fun h1 => Or.inl ⟨h1, hnow1.1⟩) Or.inr
      cases a with
      | Held | Refused _ => exact False.elim hs.up
      | Done =>
        have hupE : ipEvolvedUp c₀ evE = [] := by
          rw [ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ (Or.inl rfl)]; exact hs.up
        have hkept1 : Kept r RfcFormIpReading.ipReading (l ++ (pre ++ [evE])) (h ++ .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer .Done) := by
          rw [← List.append_assoc] at hrunInit1 ⊢
          exact ipNativeCap_kept_snoc hrunInit1 hkeptPre
            (by rw [hbelE]; simp [tookBelow, answer, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
            (by rw [habvE]; simp [tookAbove, answer]) (by rw [hupE]; exact .nil) (by rw [hdwnE]; exact .nil)
        obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeCap_close_le (s' := s') (st' := { st with q := q1 })
          atSt.runsInit (fun k r0 hm _ => atSt.inv.shadowInv.sound k r0 hm)
          atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun1 hInvCap1 hinv6' hkept1
          (le_of_eq hnow1.1.symm) hAt1 hsync1
        exact ⟨es', (fun _ => ⟨c, e4, e6, [], [], st'', atSt'⟩), hAt', hOn', (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩
      | Up u =>
        obtain ⟨u', hup_ev, hru, htr⟩ := hs.up
        have hupE : ipEvolvedUp c₀ evE = [u'] := by
          rw [ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ (Or.inl rfl)]; exact hup_ev
        have hkept1 : Kept r RfcFormIpReading.ipReading (l ++ (pre ++ [evE])) (h ++ .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer (.Up u)) := by
          rw [← List.append_assoc] at hrunInit1 ⊢
          exact ipNativeCap_kept_snoc hrunInit1 hkeptPre
            (by rw [hbelE]; simp [tookBelow, answer, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
            (by rw [habvE]; simp [tookAbove, answer])
            (by rw [hupE]; exact .cons (readUp4_to_reading u u' hru) .nil) (by rw [hdwnE]; exact .nil)
        obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeCap_close_le (s' := s') (st' := { st with q := q1 })
          atSt.runsInit (fun k r0 hm _ => atSt.inv.shadowInv.sound k r0 hm)
          atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun1 hInvCap1 hinv6' hkept1
          (le_of_eq hnow1.1.symm) hAt1 hsync1
        have hupward : ∃ up, u = .Upward up := by cases hu : u with | Upward up => exact ⟨up, rfl⟩ | ProbeDue _ _ => rw [hu] at hru; exact False.elim hru
        have herr_now : ∀ pr er, u = .Upward (.Error pr er) → min now.val (U64.max - 1) ≤ s'.host.now.val := by
          intro pr er hu; rw [hu] at hru
          rcases hs.time with ⟨htn, _, _, _, _⟩ | ⟨_, hnw⟩
          · exact (v4_deliver_untimed_no_error hs.step htn hs.below hup_ev hru).elim
          · have h1 : sSh'.host.now.val = max (min (callNow now).val (U64.max - 1)) s.host.now.val := by
              rw [hs'_eqSh]; exact hnw
            rw [hs'NowEq, h1]; have := callNow_val now; omega
        refine ⟨es', (fun _ => ⟨c, e4, e6, [], [], st'', atSt'⟩), hAt', hOn', (fun h0 => by cases h0), fun x hx why hbu => ?_⟩
        injection hx with hx; subst hx
        obtain ⟨s'', es2, hrf, _, hrel', hAt2, hOn2⟩ := ipNativeCapEvolvedRel_refused_v4 (plain4 := (.inr rfl)) now h576 u atSt'
          (fun pr d hu => ⟨by have := (htr pr d hu).1; omega, (htr pr d hu).2⟩) herr_now hupward why hbu
        exact ⟨s'', es2, hrf, hrel', hAt2, hOn2⟩
    · -- Subcase 3b: Control-only bailout (`V4DeliverLeftOwedEvolved`)
      right
      have hInvCap0 : IpNativeCapInv c e4 e6 [] [] st.groups4 st.groups6 s' q0 :=
        hInvFromSh q0Sh hq0_6 (hs'_eqSh.symm ▸ hl.inv)
      have hkeptOff : Kept r RfcFormIpReading.ipReading (l ++ pre) (h ++ [.offered (.Packet (.Ipv4 p link))]) :=
        cap_kept_pending_below (.Packet (.Ipv4 p link)) hkeptPre
      have hnow_aged : s'.host.now.val = r.latest (l ++ pre) ∧ (q0.aged = s'.host.now.val ∨ s'.host.now.val = t) := by
        by_cases hdn : drops = []
        · have hh' := hl.none_dropped hdn
          have hs'Now : s'.host.now = s.host.now := by
            have h1 : sSh'.host.now = s.host.now := by rw [hs'_eqSh]; exact congrArg (·.now) hh'
            exact hs'NowEq.trans h1
          have hqag : q0Sh.aged = st.q.aged := congrArg (·.aged) hq0_eq
          refine ⟨by rw [hlatNil hdn, hs'Now],
            Or.inl (by change q0Sh.aged = _; rw [hqag, hs'Now]; exact atSt.aged)⟩
        · have hnw := hl.now_ticked hdn
          have hnw_t : s'.host.now.val = t := by
            have h1 : sSh'.host.now.val = max (min (callNow now).val (U64.max - 1)) s.host.now.val := by
              rw [hs'_eqSh]; exact hnw
            rw [hs'NowEq, h1, ht]; simp [callNow_val]
          exact ⟨by rw [hlatCons hdn, hnw_t, hclk]; omega, Or.inr hnw_t⟩
      have hsync0 : (q0.aged = s'.host.now.val ∧ s'.host.now.val = r.latest (l ++ pre)) ∨ s'.host.now.val = t :=
        hnow_aged.2.elim (fun h1 => Or.inl ⟨h1, hnow_aged.1⟩) Or.inr
      obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeCap_close_le (s' := s') (st' := { st with q := q0 })
        atSt.runsInit (fun k r0 hm _ => atSt.inv.shadowInv.sound k r0 hm)
        atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrunPre hInvCap0 hinv6_0 hkeptOff
        (le_of_eq hnow_aged.1.symm) hAtPre hsync0
      exact ⟨hl.arrival_done,
        cap_owesOrHeldBack_of_shadow (ip_owes_of_fits_evolved (plain4 := (.inr rfl)) hInvSh atSt.v6_entries hunf hmtu0
          (Or.inl rfl) (routes4NoBcastTie_nil e4) now hl.left_owed),
        es', controlOnly_of_capAt atSt' hl.icmp_protocol, ⟨c, e4, e6, [], [], st'', atSt'⟩, hAt', hOn'⟩

end CapArriveV4

end StackGlue.Poll
