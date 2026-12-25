import StackProofs.Top.Control.Judged6
import StackProofs.Top.Glue.IpSameReading
import StackProofs.Top.Glue.PollControlRunSteps
import StackProofs.Top.Glue.PollEntryIpNativeCapSixFrame
import StackProofs.Top.Glue.PollNativeDefaultHops4
import StackProofs.Top.Glue.PollNativeErrorsCounted4
import StackProofs.Top.Glue.PollNativeRoutedLiftExpire
import StackProofs.Top.Glue.PollNativeRoutedStepSettings
import StackProofs.Top.Glue.PollNativeUnifiedIpPrepared
import StackProofs.Top.Glue.PollNativeUnifiedIpSteps
import StackProofs.Top.Glue.PollNetTraceStepQuietIpCore

/-! A call of IP that takes only silent steps at its own clock (`prepare`, `expire`) keeps the relation
between IP and its rules. -/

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

/-- A call took IP from `s` to `s3` by the silent events `E` alone, each at the clock of the call. -/
structure UnifiedTimedSteps
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (s : StackDriven.IpState R MB) (l : List IpNativeRoutedEv) (st : IpEvolvedState) (now : U64)
    (s3 : StackDriven.IpState R MB) (st2 : IpEvolvedState) (E : List IpNativeRoutedEv) : Prop where
  fitted : SameFitted s s3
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
  /-- Each end of a reassembly has its reason, or its route. -/
  explained : AccountedRun c₀ st E st2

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

/-- The relation holds after such a call, with the events of the call and at most one more: the clock of
the rules moves to the clock of the call. -/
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
      (∀ e ∈ es, IpEvQuiet e) ∧ AccountedRun c₀ st es st_fin ∧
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
      routes6Eq := sp.meta_eq.2.2.2.1.trans atSt.routes6Eq, places := atSt.places.kept sp.fitted.settled.limits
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
      control := atSt.control.longer fun run => by
        have ends := sp.explained.extends run
        rwa [hE_nil] at ends
      left := atSt.left.append_log
      noRedirect := atSt.noRedirect_after sp.redir_eq.trans
      hops := atSt.hops_after (hE_nil ▸ sp.explained.steps)
      errors := atSt.errors_after sp.fitted.limit4_eq
      now_eq := by rw [List.append_nil, hnow_same]; exact atSt.now_eq
      aged := haged_same }, (fun _ hm => nomatch hm), hE_nil ▸ sp.explained, sp.meta_eq.2.2.2.2.2, (fun _ hm => nomatch hm), rfl, rfl⟩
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
    have between : ∀ e ∈ es, Between (callNow now).val e :=
      List.forall_mem_append.mpr ⟨sp.between, List.forall_mem_singleton.mpr rfl⟩
    have hsil_es : ∀ e ∈ es, e.SilentAt c₀ (callNow now).val := fun e he => (between e he).silent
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
    have explained : AccountedRun c₀ st es st_fin := sp.explained.snoc ⟨hStepNat, fun _ => controlled_age hStepNat⟩
    exact ⟨es, st_fin, {
      cfgBase := by
        show c = { st2.settings c₀ with gateway4 := st2.gateway4, gateway6 := c.gateway6 }
        rw [sp.same.settings c₀, sp.meta_eq.1]; exact atSt.cfgBase
      addrs4Eq := sp.meta_eq.2.1.trans atSt.addrs4Eq
      routes4Eq := sp.meta_eq.2.2.1.trans atSt.routes4Eq
      routes6Eq := sp.meta_eq.2.2.2.1.trans atSt.routes6Eq, places := atSt.places.kept sp.fitted.settled.limits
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
      control := atSt.control.longer explained.extends
      left := atSt.left.append_log
      noRedirect := atSt.noRedirect_after sp.redir_eq.trans
      hops := fun plain =>
        have ⟨old, new⟩ := List.forall_mem_append.mp plain
        (AccountedRun.hops4 explained (fun e he => .of_between (between e he)) new
          (fitsClock_of_latest hnow_fin) (atSt.defaultHops old)).hops
      errors := atSt.errors_after sp.fitted.limit4_eq (errorTimes4_silent hrun_fin (List.subset_append_right _ _)
        (List.flatMap_eq_nil_iff.mpr fun e he => (hsil_es e he).2.1))
      now_eq := hnow_fin, aged := by dsimp only [st_fin]; rw [hqFinEq, hs3_call] },
      (fun e he => ipEvQuiet_of_preservesSix (IpNativeRoutedEv.preservesSix_of_time_some (hsil_es e he).2.2.2.2)),
      explained, routesFin,
      hAt_fin, by dsimp only [st_fin]; rw [hqFinEq], by dsimp only [st_fin]; rw [hqFinEq]⟩

#print axioms IpNativeUnifiedAt.timed_tail

end StackGlue.Poll
