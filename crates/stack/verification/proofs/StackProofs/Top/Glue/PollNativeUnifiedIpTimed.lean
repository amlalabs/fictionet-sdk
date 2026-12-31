import StackProofs.Top.Control.Judged6
import StackProofs.Top.Glue.IpSameReading
import StackProofs.Top.Glue.PollControlRunSteps
import StackProofs.Top.Glue.PollNativeDefaultHops4
import StackProofs.Top.Glue.PollNativeErrorsCounted4
import StackProofs.Top.Glue.PollNativeRoutedLiftArrival
import StackProofs.Top.Glue.PollNativeRoutedLiftExpire
import StackProofs.Top.Glue.PollNativeRoutedStepSettings
import StackProofs.Top.Glue.PollNativeUnifiedIpPrepared
import StackProofs.Top.Glue.PollNetTraceStepQuietIpCore

/-! A call of IP that takes only silent steps at its own clock (`prepare`, `expire`) keeps the relation
between IP and its rules. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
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

variable {apart : Prop}

variable {im : IpMemory}

theorem latest_all_some_routed
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    (es : List IpNativeRoutedEv) (t : Nat)
    (hall : ∀ e ∈ es, ipMovesTo c₀ e = some t) (hne : es ≠ []) :
    (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).latest es = t := by
  induction es with
  | nil => exact absurd rfl hne
  | cons e rest ih =>
    have he : (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).time e = some t := hall e List.mem_cons_self
    cases rest with
    | nil => simp [Machines.Rfc.latest, he]
    | cons e2 rest2 =>
      have hih := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) (by simp)
      change max (((ipOwnClockRfc c₀ e4₀ g4 g6 six₀).time e).getD 0)
        ((ipOwnClockRfc c₀ e4₀ g4 g6 six₀).latest (e2 :: rest2)) = t
      rw [he, hih]; simp

/-- The relation holds after such a call, with the events of the call and at most one more: the clock of
the rules moves to the clock of the call. -/
theorem IpNativeUnifiedAt.timed_tail
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    {now : U64} {s3 : StackDriven.IpState im} {st2 : IpEvolvedState} {E : List IpNativeRoutedEv}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hClk : s.host.now.val ≤ callTime now)
    (fitted : SameFitted s s3) (groups : IpLayerTop.groupsRead s3.host = IpLayerTop.groupsRead s.host)
    (ready : Readied (ipMem im) c₀ ⟨c, e4, e6, r4, r6, st.groups4, st.groups6⟩ (callNow now) s st E s3 st2) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ es st_fin,
      IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s3 (l ++ es) h st_fin ∧
      (∀ e ∈ es, IpEvQuiet apart e) ∧ AccountedRun c₀ st es st_fin ∧
      st_fin.q.paths.routes = st.q.paths.routes ∧
      r.At (r.clock l now) es ∧
      st_fin.q.owed = st2.q.owed ∧ st_fin.q.reasm = st2.q.reasm := by
  intro r
  have hns := atSt.noStale4
  have accounted := ready.accounted
  have run := atSt.runs.append (ready.run.mono And.left)
  have same := ipNativeRoutedRuns_same accounted.steps fun e member => ⟨_, (ready.between e member).timed⟩
  have rest {α : Type} (read : IpEvolvedState → α) := congrArg read ready.rest
  have inv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s3 st2.q := .of_routed ready.at_.inv (by
    rw [rest (·.q.six), address_limits_eq fitted.settled.limits]; exact atSt.inv.six.held_assigned)
  have hcall_eq : (callNow now).val = callTime now := callNow_val now
  have hclk : r.clock l now = (callNow now).val := by
    simp only [Machines.Rfc.clock, r, ← atSt.now_eq, ← hcall_eq]; omega
  by_cases hstill : s3.host.now = s.host.now ∧ E = []
  · have hE_nil : E = [] := hstill.2
    have hnow_same : s3.host.now = s.host.now := hstill.1
    have haged_same : st2.q.aged = s3.host.now.val := by rw [show st2 = st from runs_nil_eq (init := (· = st)) (hE_nil ▸ ready.run.runs), hnow_same]; exact atSt.aged
    have hrun_nil : RoutedDrawsRun c₀ e4₀ g4 g6 six₀ ctor (IpLayerId4.hostIds s3.host) (l ++ []) st2 := by
      simpa [hE_nil] using run
    exact ⟨[], st2, {
      cfgBase := by rw [same.settings c₀, rest (·.gateway4)]; exact atSt.cfgBase
      addrs4Eq := (rest (·.addrs4)).trans atSt.addrs4Eq
      routes4Eq := (rest (·.tried4)).trans atSt.routes4Eq
      routes6Eq := (rest (·.tried6)).trans atSt.routes6Eq
      tables := (fitted.settled.liveTables_eq.trans atSt.tables).trans same.tables.symm
      places := atSt.places.kept fitted.settled.limits
      runs := hrun_nil
      inv := by rw [same.groups4, same.groups6]; exact inv
      v6_entries := by rw [same.groups4, same.groups6]; exact ready.at_.stored
      noStale4 := by
        rw [ready.redirect]
        exact hns.imp id (fun clean entry member => clean entry (by rw [← rest (·.q.paths.routes)]; exact member))
      clean6 := atSt.clean6.of_subset_routes (fun entry member =>
        Or.inl (by rw [← rest (·.q.paths.routes)]; exact member))
      kept := kept_native_routed_silent hrun_nil atSt.kept (fun _ hm => nomatch hm)
      control := atSt.control.longer (hE_nil ▸ accounted.steps) (.inl fun _ no => nomatch no) fun run => by
        have ends := accounted.extends run
        rwa [hE_nil] at ends
      passed := atSt.passed.append_log
      redirects := atSt.redirects_after fun _ => ready.redirect.symm.trans
      hops := atSt.hops_after (hE_nil ▸ accounted.steps)
      reports := by rw [rest (·.due)]; exact atSt.reports.kept groups
      errors := atSt.errors_after fitted.limit4_eq
      now_eq := by rw [List.append_nil, hnow_same]; exact atSt.now_eq
      aged := haged_same }, (fun _ hm => nomatch hm), hE_nil ▸ accounted, rest (·.q.paths.routes), (fun _ hm => nomatch hm), rfl, rfl⟩
  · have hs3_call : s3.host.now = callNow now := by
      by_cases hEne : E = []
      · rcases ready.clock with hs | hc
        · exact absurd ⟨hs, hEne⟩ hstill
        · exact hc
      · exact ready.moved hEne
    obtain ⟨k4, k6, q_fin, hStepAge, hInvFin, hqFinEq⟩ :=
      inv.age_step (callNow now).val
        (by rw [← hs3_call]; exact inv.agedLe)
        (by rw [hs3_call])
    let ageEv : IpNativeRoutedEv := .evolved (.normal (.age (callNow now).val k4 k6))
    let es := E ++ [ageEv]
    let st_fin : IpEvolvedState := { st2 with q := q_fin }
    have hStepNat : IpNativeRoutedStep c₀ st2 ageEv st_fin :=
      ⟨(IpEvolvedStep.normal id q_fin (by simp [Whole.Ev.Reconfig]) (by
        change Whole.Step (st2.hostConfig c₀) ipChoices st2.q _ q_fin; rw [ready.at_.host]; exact hStepAge)), IpEvolvedEv.noEnd4 rfl⟩
    have hrun_fin : RoutedDrawsRun c₀ e4₀ g4 g6 six₀ ctor (IpLayerId4.hostIds s3.host) (l ++ es) st_fin := by
      rw [show l ++ es = (l ++ E) ++ [ageEv] by simp [es, List.append_assoc]]
      exact run.snoc hStepNat (.still rfl)
    have between : ∀ e ∈ es, Between (callNow now).val e :=
      List.forall_mem_append.mpr ⟨ready.between, List.forall_mem_singleton.mpr rfl⟩
    have hsil_es : ∀ e ∈ es, e.SilentAt c₀ (callNow now).val := fun e he => (between e he).silent
    have hAt_fin : r.At (r.clock l now) es := ipOwnClock_at fun e he t' ht' => by
      rw [hclk]; exact Option.some.inj (ht'.symm.trans (hsil_es e he).2.2.2.2)
    have hnow_fin : s3.host.now.val = r.latest (l ++ es) := by
      rw [IpLayerTop.latest_append, ← atSt.now_eq,
        latest_all_some_routed es (callNow now).val
            (fun e he => (ipMovesTo_outside (taken_of_outside (outside_of_between (between e he)))).trans (hsil_es e he).2.2.2.2)
          (by simp [es]),
        hs3_call]; omega
    have routesFin : st_fin.q.paths.routes = st.q.paths.routes := by
      dsimp only [st_fin]
      rw [hqFinEq]
      exact rest (·.q.paths.routes)
    have explained : AccountedRun c₀ st es st_fin := accounted.snoc ⟨hStepNat, fun _ => controlled_age hStepNat⟩
    exact ⟨es, st_fin, {
      cfgBase := by
        show c = { st2.settings c₀ with gateway4 := st2.gateway4, gateway6 := c.gateway6 }
        rw [same.settings c₀, rest (·.gateway4)]; exact atSt.cfgBase
      addrs4Eq := (rest (·.addrs4)).trans atSt.addrs4Eq
      routes4Eq := (rest (·.tried4)).trans atSt.routes4Eq
      routes6Eq := (rest (·.tried6)).trans atSt.routes6Eq
      tables := (fitted.settled.liveTables_eq.trans atSt.tables).trans same.tables.symm
      places := atSt.places.kept fitted.settled.limits
      runs := hrun_fin
      inv := by
        show IpNativeRoutedInv c e4 e6 r4 r6 st2.groups4 st2.groups6 s3 q_fin
        rw [same.groups4, same.groups6]; exact hInvFin
      noStale4 := by
        rw [ready.redirect]
        exact hns.imp id (fun clean entry member => clean entry (by rw [← routesFin]; exact member))
      clean6 := atSt.clean6.of_subset_routes (fun entry member =>
        Or.inl (by rw [← routesFin]; exact member))
      v6_entries := by
        show ReasmV6Inv (hostOf c e4 e6 st2.groups4 st2.groups6) q_fin.reasm
        rw [same.groups4, same.groups6, hqFinEq]; exact ready.at_.stored
      kept := kept_native_routed_silent hrun_fin atSt.kept
        (fun e he => ⟨(hsil_es e he).1, (hsil_es e he).2.1, (hsil_es e he).2.2.1, (hsil_es e he).2.2.2.1⟩)
      control := atSt.control.longer explained.steps (.inl fun e he => handsNone_of_silent (hsil_es e he).2.1)
        explained.extends
        (outside_of_each fun e he => outside_of_between (between e he))
      passed := atSt.passed.append_log
      redirects := atSt.redirects_after fun _ => ready.redirect.symm.trans
      hops := fun plain =>
        have ⟨old, new⟩ := List.forall_mem_append.mp plain
        (AccountedRun.hops4 explained (fun e he => .of_between (between e he))
          (exempt_of_outside (outside_of_each fun e he => outside_of_between (between e he))) new
          (fitsClock_of_latest hnow_fin fun e he => taken_of_outside (outside_of_between (between e he))) (atSt.defaultHops old)).hops
      reports := by rw [rest (·.due)]; exact atSt.reports.kept groups
      errors := atSt.errors_after fitted.limit4_eq (errorTimes4_silent hrun_fin.runs (List.subset_append_right _ _)
        (List.flatMap_eq_nil_iff.mpr fun e he => (hsil_es e he).2.1))
      now_eq := hnow_fin, aged := by dsimp only [st_fin]; rw [hqFinEq, hs3_call] },
      (fun e he => ipEvQuiet_of_between c₀ (between e he)),
      explained, routesFin,
      hAt_fin, by dsimp only [st_fin]; rw [hqFinEq], by dsimp only [st_fin]; rw [hqFinEq]⟩

end StackGlue.Poll
