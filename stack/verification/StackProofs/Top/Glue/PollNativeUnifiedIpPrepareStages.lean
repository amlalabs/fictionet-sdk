import StackProofs.Top.Control.Judged6
import StackProofs.Top.Glue.PollNativeRoutedStepSettings
import StackProofs.Top.Glue.PollNativeRoutedLiftPrepareStages
import StackProofs.Top.Glue.PollNativeUnifiedIpPrepared

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open IpLayerFrontFitting IpLayerExpire IpLayerPmtu
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- A call took IP from `s` to `s3` by the silent events `E` alone, each at the clock of the call,
and left no reassembly past its deadline. -/
structure UnifiedTimedSteps
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (s : StackDriven.IpState R MB) (l : List IpNativeRoutedEv) (st : IpEvolvedState) (now : U64)
    (s3 : StackDriven.IpState R MB) (st2 : IpEvolvedState) (E : List IpNativeRoutedEv) : Prop where
  limits : s3.host.address_limits = s.host.address_limits
  six_eq : s3.host.six = s.host.six
  runs_E : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀) (l ++ E) st2
  between : ∀ e ∈ E, Between (callNow now).val e
  meta_eq : st2.gateway4 = st.gateway4 ∧ st2.addrs4 = st.addrs4 ∧ st2.routes4 = st.routes4 ∧
    st2.routes6 = st.routes6 ∧ st2.q.six = st.q.six ∧ st2.q.paths.routes = st.q.paths.routes
  same : st2.SameSettings st
  aged_nil : E = [] → st2.q.aged = st.q.aged
  hostConfig2 : st2.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6
  inv3 : IpNativeUnifiedInv c e4 e6 r4 r6 st.groups4 st.groups6 s3 st2.q
  inv6_2 : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) st2.q.reasm
  redir_eq : redirOf s3.host = redirOf s.host
  now_or : s3.host.now = s.host.now ∨ s3.host.now = callNow now
  moves_now : E ≠ [] → s3.host.now = callNow now
  not_due : ∀ kr ∈ st2.q.reasm, (callNow now).val < kr.2.deadline

theorem latest_all_some_routed
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    (es : List IpNativeRoutedEv) (t : Nat)
    (hall : ∀ e ∈ es, ipNativeRoutedTime c₀ e = some t) (hne : es ≠ []) :
    (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest es = t := by
  induction es with
  | nil => exact absurd rfl hne
  | cons e rest ih =>
    have he : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).time e = some t := hall e List.mem_cons_self
    cases rest with
    | nil => simp [Machines.Rfc.latest, he]
    | cons e2 rest2 =>
      have hih := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) (by simp)
      change max (((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).time e).getD 0)
        ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest (e2 :: rest2)) = t
      rw [he, hih]; simp

theorem kept_append_silent_routed
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {l es : List IpNativeRoutedEv} {h : List IpEv} {st' : IpEvolvedState}
    (hrun : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) st')
    (hkept : Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)
    (hsil : ∀ e ∈ es, ipNativeRoutedBelow c₀ e = [] ∧ ipNativeRoutedAbove c₀ e = [] ∧
      ipNativeRoutedUp c₀ e = [] ∧ ipNativeRoutedDown c₀ e = []) :
    Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ es) h := by
  refine ⟨⟨st', hrun⟩, ?_, ?_, ?_, ?_⟩
  · simpa [ipNativeRoutedRfc, Machines.Rfc.ofSteps, List.flatMap_append,
      List.flatMap_eq_nil_iff.mpr (fun e he => (hsil e he).1)] using hkept.below
  · simpa [ipNativeRoutedRfc, Machines.Rfc.ofSteps, List.flatMap_append,
      List.flatMap_eq_nil_iff.mpr (fun e he => (hsil e he).2.1)] using hkept.above
  · simpa [Machines.Rfc.madeUp, ipNativeRoutedRfc, Machines.Rfc.ofSteps, List.flatMap_append,
      List.flatMap_eq_nil_iff.mpr (fun e he => (hsil e he).2.2.1)] using hkept.up
  · simpa [Machines.Rfc.madeDown, ipNativeRoutedRfc, Machines.Rfc.ofSteps, List.flatMap_append,
      List.flatMap_eq_nil_iff.mpr (fun e he => (hsil e he).2.2.2)] using hkept.down

theorem _root_.IpLayerTop.IpNativeRoutedEv.preservesSix_of_time_some
    {c₀ : Config} {ev : IpNativeRoutedEv} {t : Nat}
    (timed : ipNativeRoutedTime c₀ ev = some t) : ev.PreservesSix := by
  cases ev with
  | evolved e => exact IpEvolvedEv.preservesSix_of_time_some timed
  | orderedExpire4 _ _ _ | routedRedirect4 => trivial

/-- The relation holds after such a call, with the events of the call and at most one more. -/
theorem IpNativeUnifiedAt.timed_tail
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    {now : U64} {s3 : StackDriven.IpState R MB} {st2 : IpEvolvedState} {E : List IpNativeRoutedEv}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hClk : s.host.now.val ≤ callTime now)
    (sp : UnifiedTimedSteps c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l st now s3 st2 E) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ es st_fin,
      IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s3 (l ++ es) h st_fin ∧
      (∀ e ∈ es, e.PreservesSix) ∧
      st_fin.q.paths.routes = st.q.paths.routes ∧
      r.At (r.clock l now) es ∧
      st_fin.q.owed = st2.q.owed ∧ st_fin.q.reasm = st2.q.reasm := by
  intro r
  have hns := atSt.noStale4
  have hcall_eq : (callNow now).val = callTime now := callNow_val now
  have hclk : r.clock l now = (callNow now).val := by
    simp only [Machines.Rfc.clock, r, ← atSt.now_eq, ← hcall_eq]; omega
  by_cases hstill : s3.host.now = s.host.now ∧ E = []
  · have hE_nil : E = [] := hstill.2
    have hnow_same : s3.host.now = s.host.now := hstill.1
    have haged_same : st2.q.aged = s3.host.now.val := by rw [sp.aged_nil hE_nil, hnow_same]; exact atSt.aged
    have hrun_nil : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀) (l ++ []) st2 := by
      simpa [hE_nil] using sp.runs_E
    have hrunInit_nil : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ []) st2 :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun_nil
    exact ⟨[], st2, {
      cfgBase := by rw [sp.same.settings c₀, sp.meta_eq.1]; exact atSt.cfgBase
      addrs4Eq := sp.meta_eq.2.1.trans atSt.addrs4Eq
      routes4Eq := sp.meta_eq.2.2.1.trans atSt.routes4Eq
      routes6Eq := sp.meta_eq.2.2.2.1.trans atSt.routes6Eq, places := atSt.places.kept sp.limits
      runs := hrun_nil
      inv := by rw [sp.same.groups4, sp.same.groups6]; exact sp.inv3
      v6_entries := by rw [sp.same.groups4, sp.same.groups6]; exact sp.inv6_2
      noStale4 := by
        rw [sp.redir_eq]
        exact hns.imp id (fun clean entry member => clean entry (by rw [← sp.meta_eq.2.2.2.2.2]; exact member))
      lt1280NoV6 := fun hLow => by rw [sp.six_eq]; exact atSt.lt1280NoV6 hLow
      clean6 := atSt.clean6.of_subset_routes (fun entry member =>
        Or.inl (by rw [← sp.meta_eq.2.2.2.2.2]; exact member))
      kept := kept_append_silent_routed hrunInit_nil atSt.kept (fun _ hm => nomatch hm)
      now_eq := by rw [List.append_nil, hnow_same]; exact atSt.now_eq
      aged := haged_same }, (fun _ hm => nomatch hm), sp.meta_eq.2.2.2.2.2, (fun _ hm => nomatch hm), rfl, rfl⟩
  · have hs3_call : s3.host.now = callNow now := by
      by_cases hEne : E = []
      · rcases sp.now_or with hs | hc
        · exact absurd ⟨hs, hEne⟩ hstill
        · exact hc
      · exact sp.moves_now hEne
    obtain ⟨k4, k6, q_finSh, hStepAgeSh, hInvFinSh, hqFinEqSh⟩ :=
      sp.inv3.shadowRouted.age_step (callNow now).val
        (by rw [← hs3_call]; exact sp.inv3.shadowRouted.agedLe)
        (by change (callNow now).val ≤ s3.host.now.val; rw [hs3_call])
    let q_fin : Whole.State := { q_finSh with six := st2.q.six }
    have ⟨hSameSix, hStepAge⟩ := wholeStep_lift_six hStepAgeSh st2.q.six
    have hInvFin : IpNativeUnifiedInv c e4 e6 r4 r6 st.groups4 st.groups6 s3 q_fin :=
      sp.inv3.of_shadowStep rfl rfl hSameSix hInvFinSh
    have hqFinEq : q_fin =
        { st2.q with
          paths := { st2.q.paths with paths := q_fin.paths.paths }
          pmtu4 := q_fin.pmtu4
          aged := (callNow now).val } := by
      dsimp only [q_fin]
      rw [hqFinEqSh]
      rfl
    let ageEv : IpNativeRoutedEv := .evolved (.normal (.age (callNow now).val k4 k6))
    let es := E ++ [ageEv]
    let st_fin : IpEvolvedState := { st2 with q := q_fin }
    have hStepNat : IpNativeRoutedStep c₀ st2 ageEv st_fin :=
      ⟨(IpEvolvedStep.normal id q_fin (by simp [Whole.Ev.Reconfig]) (by
        change Whole.Step (st2.hostConfig c₀) ipChoices st2.q _ q_fin; rw [sp.hostConfig2]; exact hStepAge)), IpEvolvedEv.noEnd4 rfl⟩
    have hrun_fin : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀) (l ++ es) st_fin := by
      rw [show l ++ es = (l ++ E) ++ [ageEv] by simp [es, List.append_assoc]]
      exact sp.runs_E.snoc hStepNat
    have hrunInit_fin : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) st_fin :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun_fin
    have hsil_es : ∀ e ∈ es, ipNativeRoutedBelow c₀ e = [] ∧ ipNativeRoutedAbove c₀ e = [] ∧
        ipNativeRoutedUp c₀ e = [] ∧ ipNativeRoutedDown c₀ e = [] ∧ ipNativeRoutedTime c₀ e = some (callNow now).val := by
      intro e he; rcases List.mem_append.mp he with h1 | h2
      · exact sp.sil_E e h1
      · simp only [List.mem_singleton] at h2; subst h2; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hAt_fin : r.At (r.clock l now) es := fun e he t' ht' => by
      have := (hsil_es e he).2.2.2.2; change ipNativeRoutedTime c₀ e = some t' at ht'
      rw [this, Option.some.injEq] at ht'; rw [← ht', hclk]
    have hnow_fin : s3.host.now.val = r.latest (l ++ es) := by
      rw [IpLayerTop.latest_append, ← atSt.now_eq,
        latest_all_some_routed es (callNow now).val (fun e he => (hsil_es e he).2.2.2.2) (by simp [es]),
        hs3_call]; omega
    have routesFin : st_fin.q.paths.routes = st.q.paths.routes := by
      dsimp only [st_fin]
      rw [hqFinEq]
      exact sp.meta_eq.2.2.2.2.2
    exact ⟨es, st_fin, {
      cfgBase := by
        show c = { st2.settings c₀ with gateway4 := st2.gateway4, gateway6 := c.gateway6 }
        rw [sp.same.settings c₀, sp.meta_eq.1]; exact atSt.cfgBase
      addrs4Eq := sp.meta_eq.2.1.trans atSt.addrs4Eq
      routes4Eq := sp.meta_eq.2.2.1.trans atSt.routes4Eq
      routes6Eq := sp.meta_eq.2.2.2.1.trans atSt.routes6Eq, places := atSt.places.kept sp.limits
      runs := hrun_fin
      inv := by
        show IpNativeUnifiedInv c e4 e6 r4 r6 st2.groups4 st2.groups6 s3 q_fin
        rw [sp.same.groups4, sp.same.groups6]; exact hInvFin
      noStale4 := by
        rw [sp.redir_eq]
        exact hns.imp id (fun clean entry member => clean entry (by rw [← routesFin]; exact member))
      lt1280NoV6 := fun hLow => by rw [sp.six_eq]; exact atSt.lt1280NoV6 hLow
      clean6 := atSt.clean6.of_subset_routes (fun entry member =>
        Or.inl (by rw [← routesFin]; exact member))
      v6_entries := by
        show ReasmV6Inv (hostOf c e4 e6 st2.groups4 st2.groups6) q_fin.reasm
        rw [sp.same.groups4, sp.same.groups6, hqFinEq]; exact sp.inv6_2
      kept := kept_append_silent_routed hrunInit_fin atSt.kept
        (fun e he => ⟨(hsil_es e he).1, (hsil_es e he).2.1, (hsil_es e he).2.2.1, (hsil_es e he).2.2.2.1⟩)
      now_eq := hnow_fin, aged := by dsimp only [st_fin]; rw [hqFinEq, hs3_call] },
      (fun e he => IpNativeRoutedEv.preservesSix_of_time_some (hsil_es e he).2.2.2.2),
      routesFin,
      hAt_fin, by dsimp only [st_fin]; rw [hqFinEq], by dsimp only [st_fin]; rw [hqFinEq]⟩

/-- The state with the held IPv6 addresses of `Ip` itself has the configuration of `Ip`. -/
theorem IpNativeUnifiedAt.shadow_config
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    let shadow : IpEvolvedState := { st with q := withShadowQSix st.q s.host.six e6 }
    st.q.six.held = shadow.q.six.held ∧ st.q.six.defaultRouter = shadow.q.six.defaultRouter ∧
      shadow.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
  intro shadow
  have held : st.q.six.held = shadow.q.six.held := atSt.inv.six.held
  have router : st.q.six.defaultRouter = shadow.q.six.defaultRouter := by
    change st.q.six.defaultRouter = (shadowQSixOf e6 s.host.six).defaultRouter
    unfold Whole.Six.defaultRouter shadowQSixOf
    rw [atSt.inv.six.gateway, atSt.inv.six.router]
  exact ⟨held, router,
    (IpEvolvedState.hostConfig_withSix c₀ shadow st.q.six held router).symm.trans atSt.hostConfig_eq⟩

structure UnifiedPrepareStagesPost
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (s : StackDriven.IpState R MB) (l : List IpNativeRoutedEv) (st : IpEvolvedState) (now : U64)
    (o : Option (layer.Header (Frame U32))) (s3 : StackDriven.IpState R MB)
    (st1 st2 : IpEvolvedState) (E : List IpNativeRoutedEv) : Prop extends
    UnifiedTimedSteps c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l st now s3 st2 E where
  prep_ok : (ipTakes R MB).LayerInst.prepare s now = ok (o, s3)
  o_nil_if_owed_nil : st2.q.owed = [] → o = none
  owed_of_left : LeftOwed (ipMem R MB) s.host (callNow now) → st1.q.owed ≠ []
  some_of_owed : s.deferred_at = core.num.U64.MAX → s.retry = none → st2.q.owed ≠ [] → o.isSome
  owed_extra : ∃ extra, st2.q.owed = st1.q.owed ++ extra ∧ ∀ f ∈ extra, f.bytes.length ≤ 1280
  head_fit : ∀ f rest, st1.q.owed = f :: rest →
    ∃ (q1 : icmp.Icmp (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
        (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
        (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
        (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize))
      (entries active : Slice Pmtu6),
      Owes (ipMem R MB) q1 (f :: rest) ∧
      (ipMem R MB).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref s3.host.pmtu6 = ok entries ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6)
        entries { «end» := owedCount s3.host } = ok active ∧
      IpHeadFitsAt (ipMem R MB) q1 active s3.host.payload_max.2 (callNow now) s3.host.config.path_mtu_expiry_ms.2 ∧
      (callNow now = s3.host.now ∨ active.length = 0)
  /-- Each end of a reassembly has its reason, or its route. -/
  explained : AccountedRun c₀ st E st2

/-- Such a run is one over any IPv6 record with the same addresses and the same router. -/
theorem AccountedRun.lift_six {c₀ : Config} {st st' : IpEvolvedState} {es : List IpNativeRoutedEv}
    {realSix : Whole.Six} (kept : ∀ e ∈ es, e.PreservesSix) (held : realSix.held = st.q.six.held)
    (router : realSix.defaultRouter = st.q.six.defaultRouter) (run : AccountedRun c₀ st es st') :
    st'.q.six = st.q.six ∧ AccountedRun c₀ { st with q := { st.q with six := realSix } } es
      { st' with q := { st'.q with six := realSix } } := by
  induction run with
  | nil here => subst here; exact ⟨rfl, .nil rfl⟩
  | @snoc _ a b e _ one grown =>
    obtain ⟨same, before⟩ := grown fun x member => kept x (List.mem_append_left _ member)
    have heldA := held.trans (congrArg Whole.Six.held same.symm)
    have routerA := router.trans (congrArg Whole.Six.defaultRouter same.symm)
    obtain ⟨sameB, lifted⟩ := ipNativeRoutedStep_lift_six
      (kept e (List.mem_append_right _ (List.mem_singleton_self _))) heldA routerA one.1
    exact ⟨sameB.trans same, before.snoc ⟨lifted, fun past => (one.2 past).withSix realSix heldA routerA⟩⟩

/-- Run the routed native staging on the shadow and lift just its silent
suffix to the same reached public state and the actual native IPv6 capacity. -/
theorem ipNativeUnifiedAt_prepare_stages
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64)
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hClk : s.host.now.val ≤ callTime now) :
    ∃ o s3 st1 st2 E,
      UnifiedPrepareStagesPost c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l st now o s3 st1 st2 E := by
  let stSh : IpEvolvedState := { st with q := withShadowQSix st.q s.host.six e6 }
  obtain ⟨hHeld, hRouter, hConfig⟩ := atSt.shadow_config
  have hSpecReal : IpLayerRuns.SpecInv st.q := ipNativeRoutedRuns_specInv atSt.runsInit
  have hSpec : IpLayerRuns.SpecInv stSh.q := hSpecReal
  obtain ⟨choice, postSh, firstSh, lastSh, events, sp⟩ :=
    ipNativeRouted_prepare_stages_from (st := stSh) (l := []) now
      atSt.inv.shadowRouted atSt.v6_entries hConfig atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq
      hSpec (Machines.Rfc.Runs.nil (init := (· = stSh)) rfl) atSt.noStale4 atSt.clean6 hClk
  obtain ⟨post, run, hSix, hLim, hShadow⟩ := sixLim_transport
    (f := fun ip => (ipTakes R MB).LayerInst.prepare ip now)
    (fun s0 x lim => ip_layer_prepare_sixLim (ipMem R MB) s0 now x lim) sp.prep_ok
  have suffix : Machines.Rfc.Runs (· = stSh) (IpNativeRoutedStep c₀) events lastSh := by
    simpa only [List.nil_append] using sp.runs_E
  obtain ⟨hSixLast, suffixReal⟩ := ipNativeRoutedRuns_lift_six
    (fun ev member => IpNativeRoutedEv.preservesSix_of_time_some (c₀ := c₀) (sp.between ev member).timed)
    hHeld hRouter suffix
  let first : IpEvolvedState := { firstSh with q := { firstSh.q with six := st.q.six } }
  let last : IpEvolvedState := { lastSh with q := { lastSh.q with six := st.q.six } }
  have runReal : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor)
      (IpNativeRoutedStep c₀) (l ++ events) last :=
    ipNativeRouted_runs_append atSt.runs suffixReal
  have same : last.SameSettings st := by
    obtain ⟨a, b, c, d, e, f, g⟩ := ipNativeRoutedRuns_same suffixReal
      fun ev member => ⟨_, (sp.between ev member).timed⟩
    exact ⟨a, b, c, d, e, f, g⟩
  have inv : IpNativeUnifiedInv c e4 e6 r4 r6 st.groups4 st.groups6 post last.q :=
    atSt.inv.of_shadowStep hSix hLim hSixLast (hShadow.symm ▸ sp.inv3)
  have hHost : last.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 :=
    (IpEvolvedState.hostConfig_withSix c₀ lastSh st.q.six
      (hHeld.trans (congrArg Whole.Six.held hSixLast.symm))
      (hRouter.trans (congrArg Whole.Six.defaultRouter hSixLast.symm))).trans sp.hostConfig2
  have sameNow : post.host.now = postSh.host.now := congrArg (·.host.now) hShadow
  have sameRedir : redirOf post.host = redirOf postSh.host :=
    congrArg (fun ip => redirOf ip.host) hShadow
  refine ⟨choice, post, first, last, events, {
    prep_ok := run
    limits := hLim
    six_eq := hSix
    runs_E := runReal
    between := sp.between
    meta_eq := ⟨sp.meta_eq.1, sp.meta_eq.2.1, sp.meta_eq.2.2.1, sp.meta_eq.2.2.2.1, rfl,
      sp.meta_eq.2.2.2.2.2⟩
    same := same
    aged_nil := sp.aged_nil
    hostConfig2 := hHost
    inv3 := inv
    inv6_2 := sp.inv6_2
    redir_eq := sameRedir.trans sp.redir_eq
    now_or := by rw [sameNow]; exact sp.now_or
    moves_now := fun hne => sameNow.trans (sp.moves_now hne)
    not_due := sp.not_due
    o_nil_if_owed_nil := sp.o_nil_if_owed_nil
    owed_of_left := sp.owed_of_left
    some_of_owed := sp.some_of_owed
    owed_extra := sp.owed_extra
    head_fit := ?_
    explained := (AccountedRun.lift_six
      (fun ev member => IpNativeRoutedEv.preservesSix_of_time_some (c₀ := c₀) (sp.between ev member).timed)
      hHeld hRouter sp.explained).2 }⟩
  intro f rest hHead
  obtain ⟨ring, entries, active, owed, read, segment, fits, clock⟩ := sp.head_fit f rest hHead
  have samePmtu : post.host.pmtu6 = postSh.host.pmtu6 := congrArg (·.host.pmtu6) hShadow
  have sameCount : owedCount post.host = owedCount postSh.host :=
    congrArg (fun ip => owedCount ip.host) hShadow
  have sameValues : post.host.payload_max = postSh.host.payload_max := congrArg (·.host.payload_max) hShadow
  have sameConfig : post.host.config = postSh.host.config := congrArg (·.host.config) hShadow
  refine ⟨ring, entries, active, owed, ?_, ?_, ?_, ?_⟩
  · rw [samePmtu]; exact read
  · rw [sameCount]; exact segment
  · rw [sameValues, sameConfig]; exact fits
  · rw [sameNow]; exact clock

#print axioms IpNativeUnifiedAt.timed_tail
#print axioms ipNativeUnifiedAt_prepare_stages

end StackGlue.Poll
