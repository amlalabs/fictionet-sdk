import StackProofs.Top.Glue.PollNativeUnifiedIpRel
import StackProofs.Top.Glue.PollNativeRoutedLiftOps
import StackProofs.Top.Glue.PollNativeRoutedLiftPreparedOps
import StackProofs.Top.Glue.PollEntryIpNativeCapOps
import StackProofs.Top.Glue.PollNetTraceStepQuietIpCore

/-! Native path calls recorded on the unified routed relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerPmtu IpLayerPathReport IpLayerV4 IpLayerV6 IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerSix IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section UnifiedIpCoreOps

variable {R MB : Usize}

private theorem unified_forall₂_snoc {α β : Type} {P : α → β → Prop}
    {xs : List α} {ys : List β} {x : α} {y : β}
    (h : List.Forall₂ P xs ys) (hxy : P x y) : List.Forall₂ P (xs ++ [x]) (ys ++ [y]) := by
  induction h with
  | nil => exact .cons hxy .nil
  | cons hab _ ih => exact .cons hab ih

theorem ipNativeUnifiedRel_call_maxSizes_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l₀ l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (query : U32 × U32 × U8)
    (rel : IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ ans es, Ip.max_sizes4 (ipMem R MB) s now query = ok ans ∧
      IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s (l ++ es)
        (h ++ [.above (.call (.maxSizes query)), .up (.answer (.sizes ans))]) ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨⟨c, e4, e6, r4, r6, st, atSt⟩, htail⟩ := rel
  obtain ⟨ans, hansSh, hstepSh⟩ :=
    ipNativeRoutedInv_max_sizes4 now query atSt.inv.shadowRouted atSt.aged
  have hans : Ip.max_sizes4 (ipMem R MB) s now query = ok ans :=
    sixLim_transport_read (f := fun s0 => Ip.max_sizes4 (ipMem R MB) s0 now query)
      (fun s0 x lim => ip_max_sizes4_sixLim (ipMem R MB) s0 now query x lim) hansSh
  have hstep : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q
      (.maxSizes ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩
        ans.1.val ans.2.val) st.q := (wholeStep_lift_six hstepSh st.q.six).2
  let ev : IpNativeRoutedEv :=
    .evolved (.normal (.maxSizes ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩
      ans.1.val ans.2.val))
  have hRuns' := atSt.snoc_normal hstep (by simp [Whole.Ev.Reconfig])
  have hRunsInit' : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) st :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
      hRuns'
  have hB : ipNativeRoutedBelow c₀ ev = [] := rfl
  have hA : ipNativeRoutedAbove c₀ ev = [.maxSizes
    ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩] := rfl
  have hU : ipNativeRoutedUp c₀ ev = [.maxSizes ans.1.val ans.2.val] := rfl
  have hD : ipNativeRoutedDown c₀ ev = [] := rfl
  have hKept' : Kept r RfcFormIpReading.ipReading (l ++ [ev])
      (h ++ [.above (.call (.maxSizes query)), .up (.answer (.sizes ans))]) := by
    refine ⟨⟨st, hRunsInit'⟩, ?_, ?_, ?_, ?_⟩
    · simpa [tookBelow_append, tookBelow, r, ipNativeRoutedRfc, Machines.Rfc.ofSteps,
        hB, List.flatMap_append] using atSt.kept.below
    · change (l ++ [ev]).flatMap (ipNativeRoutedAbove c₀) =
        tookAbove RfcFormIpReading.ipReading []
          (h ++ [.above (.call (.maxSizes query)), .up (.answer (.sizes ans))])
      rw [List.flatMap_append, List.flatMap_singleton, hA, tookAbove_append]
      exact congrArg (· ++ [Whole.FromTransport.maxSizes
        ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩]) atSt.kept.above
    · have up : RfcFormIpReading.ipReading.up (.answer (.sizes ans)) (.maxSizes ans.1.val ans.2.val) :=
        ⟨rfl, rfl⟩
      simpa [Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil,
        r, ipNativeRoutedRfc, Machines.Rfc.ofSteps, hU, List.flatMap_append] using
        unified_forall₂_snoc atSt.kept.up up
    · simpa [Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons,
        List.filterMap_nil, r, ipNativeRoutedRfc, Machines.Rfc.ofSteps, hD, List.flatMap_append] using
        atSt.kept.down
  have hAt : r.At (r.clock l now) [ev] := fun x hx _ ht => by
    simp only [List.mem_singleton] at hx; subst hx; cases ht
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  exact ⟨ans, [ev], hans, ⟨⟨c, e4, e6, r4, r6, st, { atSt with
    places := atSt.places.kept (by keeps_places), runs := hRuns'
    kept := hKept'
    control := atSt.control.step (atSt.step_normal hstep (by simp [Whole.Ev.Reconfig]))
    left := atSt.left.append (by simp)
    noRedirect := atSt.noRedirect_after
    hops := atSt.hops_step (atSt.step_normal hstep (by simp [Whole.Ev.Reconfig]))
    errors := atSt.errors_after
    now_eq := by rw [atSt.now_eq, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero] }⟩,
    htail.snoc (by simp [ev, IpEvQuiet])⟩, hAt,
    ipNativeRouted_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.shadowRouted.sound k r0 hm)
      hRunsInit' atSt.inv.shadowRouted.heldNone
      (atSt.inv.shadowRouted.owedFits hMtu) hAt⟩

theorem ipNativeUnifiedRel_call_maxSizes
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (query : U32 × U32 × U8)
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ ans es, Ip.max_sizes4 (ipMem R MB) s now query = ok ans ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s (l ++ es)
        (h ++ [.above (.call (.maxSizes query)), .up (.answer (.sizes ans))]) ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨ans, es, hcall, hrel, hAt, hOn⟩ := ipNativeUnifiedRel_call_maxSizes_quiet now query ⟨rel, .refl⟩
  exact ⟨ans, es, hcall, hrel.1, hAt, hOn⟩

theorem ipNativeUnifiedRel_call_pathTooBig_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l₀ l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (t : fictionet_interface_datagrams.TooBig)
    (rel : IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, Ip.path_too_big (ipMem R MB) s now t = ok s' ∧
      s'.host.six = s.host.six ∧
      IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ es)
        (h ++ [.above (.call (.pathTooBig t)), .up (.answer .taken)]) ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨⟨c, e4, e6, r4, r6, st, atSt⟩, htail⟩ := rel
  have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, atSt.now_eq]
  let sSh := withShadowSix s e6
  obtain ⟨eff, _, htickPost⟩ := host_tick_val (ipMem R MB) sSh.host now
  have htick_ok := htickPost.run
  have heff_v : eff.val = max s.host.now.val (min now.val (U64.max - 1)) := htickPost.eff_val
  have htick_eq := htickPost.host_eq; subst htick_eq
  have heff_ge : s.host.now.val ≤ eff.val := by omega
  have heff_clk : eff.val = r.clock l now := by rw [hclk, heff_v]; omega
  have hnowMax : s.host.now.val < U64.max := atSt.inv.shadowRouted.nowBelowMax
  have hinvT := atSt.inv.shadowRouted.with_now heff_ge (by omega)
  have hnowT : min now.val (U64.max - 1) ≤ eff.val := by omega
  obtain ⟨k4, k6, qaSh, hStepASh, hInvA, hShapeA⟩ :=
    hinvT.age_step eff.val (by change st.q.aged ≤ eff.val; rw [atSt.aged]; exact heff_ge) (le_refl _)
  have htickT : Host.tick (ipMem R MB) { sSh.host with now := eff } now =
      ok (eff, { sSh.host with now := eff }) := by
    rw [host_tick_spec]
    have hng : ¬ (callNow now > eff) := fun hgt => by
      have h1 : eff.val < (callNow now).val := hgt; rw [callNow_val] at h1; omega
    simp [hng]
  have hsame : Ip.path_too_big (ipMem R MB) sSh now t =
      Ip.path_too_big (ipMem R MB) { sSh with host := { sSh.host with now := eff } } now t := by
    unfold Ip.path_too_big; rw [htick_ok, htickT]
  have hfam : ∃ sSh' qSh',
      Ip.path_too_big (ipMem R MB) { sSh with host := { sSh.host with now := eff } } now t = ok sSh' ∧
      sSh'.host.now = eff ∧
      Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices qaSh
        (.pathTooBig eff.val (RfcFormIpReading.ipReportOf t)) qSh' ∧
      IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 sSh' qSh' ∧
      qSh'.paths.routes = qaSh.paths.routes ∧ qSh'.reasm = qaSh.reasm ∧ qSh'.aged = qaSh.aged ∧
      redirOf sSh'.host = redirOf sSh.host := by
    cases hdest : t.destination with
    | V4 d => exact ipNativeRoutedInv_path_report_v4 now t d hdest hInvA (by rw [hShapeA]) hnowT
    | V6 d => exact ipNativeRoutedInv_path_report_v6 now t d hdest hInvA (by rw [hShapeA]) hnowT
  obtain ⟨sSh', qSh', hrunT, hnowSh', hStepPSh, hInvSh', hroutes', hreasm', haged', hSameRedirect⟩ := hfam
  obtain ⟨s', hrunReal, hSix', hLim', hShEq'⟩ :=
    sixLim_transport_state (f := fun s0 => Ip.path_too_big (ipMem R MB) s0 now t)
      (fun s0 x lim => ip_path_too_big_sixLim (ipMem R MB) s0 now t x lim)
      (hsame.trans hrunT : Ip.path_too_big (ipMem R MB) (withShadowSix s e6) now t = ok sSh')
  have hnow' : s'.host.now = eff :=
    (congrArg (·.host.now) hShEq').trans hnowSh'
  have hRedir' : redirOf s'.host = redirOf s.host := by
    have h1 : redirOf (withShadowSix s' e6).host = redirOf sSh'.host :=
      congrArg (fun x => redirOf x.host) hShEq'
    exact h1.trans hSameRedirect
  have ⟨hQaSix, hStepA⟩ := wholeStep_lift_six hStepASh st.q.six
  have ⟨hQpSix, hStepP⟩ := wholeStep_lift_six hStepPSh st.q.six
  let qa := { qaSh with six := st.q.six }
  let q' := { qSh' with six := st.q.six }
  let eva : IpNativeRoutedEv := .evolved (.normal (.age eff.val k4 k6))
  let evp : IpNativeRoutedEv := .evolved (.normal (.pathTooBig eff.val (RfcFormIpReading.ipReportOf t)))
  have hHostA : ({ st with q := qa } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 :=
    have keeps := takenStep_keeps_host (takenStep_self.2 hStepA) (by simp [Whole.Ev.SetsHost])
    (IpEvolvedState.hostConfig_of_now (q := st.q) (q' := qa) rfl keeps.1 keeps.2
      (ipEvolved_takenStep_gateway4 (takenStep_self.2 hStepA))).trans atSt.hostConfig_eq
  have more : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) [eva, evp] { st with q := q' } :=
    .snoc (log := [eva]) (.snoc (log := []) (.nil rfl) (atSt.step_normal hStepA (by simp [Whole.Ev.Reconfig]))) ⟨(IpEvolvedStep.normal id q' (by simp [Whole.Ev.Reconfig]) (by
      change Whole.Step (({ st with q := qa } : IpEvolvedState).hostConfig c₀) ipChoices qa _ q'
      rw [hHostA]; exact hStepP)), IpEvolvedEv.noEnd4 rfl⟩
  have hRunsP := runs_append_list atSt.runs more
  have hRunsInit' : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ [eva, evp]) { st with q := q' } :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
      hRunsP
  have hInvUni' : IpNativeUnifiedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q' :=
    atSt.inv.of_shadowStep hSix' hLim' (hQpSix.trans hQaSix) (hShEq'.symm ▸ hInvSh')
  have hRoutesEq : q'.paths.routes = st.q.paths.routes := by
    show qSh'.paths.routes = st.q.paths.routes
    rw [hroutes', hShapeA]
    rfl
  have hB : [eva, evp].flatMap (ipNativeRoutedBelow c₀) = [] := rfl
  have hA : [eva, evp].flatMap (ipNativeRoutedAbove c₀) =
      [.pathTooBig (RfcFormIpReading.ipReportOf t)] := rfl
  have hU : [eva, evp].flatMap (ipNativeRoutedUp c₀) = [.pathTaken] := rfl
  have hD : [eva, evp].flatMap (ipNativeRoutedDown c₀) = [] := rfl
  have hKept' : Kept r RfcFormIpReading.ipReading (l ++ [eva, evp])
      (h ++ [.above (.call (.pathTooBig t)), .up (.answer .taken)]) := by
    refine ⟨⟨_, hRunsInit'⟩, ?_, ?_, ?_, ?_⟩
    · simpa only [tookBelow_append, tookBelow, r, ipNativeRoutedRfc, Machines.Rfc.ofSteps,
        List.flatMap_append, hB, List.append_nil] using atSt.kept.below
    · change (l ++ [eva, evp]).flatMap (ipNativeRoutedAbove c₀) =
        tookAbove RfcFormIpReading.ipReading [] (h ++ [.above (.call (.pathTooBig t)), .up (.answer .taken)])
      rw [List.flatMap_append, hA, tookAbove_append]
      exact congrArg (· ++ [Whole.FromTransport.pathTooBig (RfcFormIpReading.ipReportOf t)]) atSt.kept.above
    · have up : RfcFormIpReading.ipReading.up (.answer .taken) .pathTaken := trivial
      simpa only [Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil,
        r, ipNativeRoutedRfc, Machines.Rfc.ofSteps, List.flatMap_append, hU, List.filterMap_append] using
        unified_forall₂_snoc atSt.kept.up up
    · simpa only [Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons,
        List.filterMap_nil, r, ipNativeRoutedRfc, Machines.Rfc.ofSteps, List.flatMap_append, hD, List.filterMap_append,
        List.append_nil] using atSt.kept.down
  have hAt : r.At (r.clock l now) [eva, evp] := by
    intro x hx tx htx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> (
      change some eff.val = some tx at htx; injection htx with htx; omega)
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  exact ⟨s', [eva, evp], hrunReal, hSix', ⟨⟨c, e4, e6, r4, r6, { st with q := q' }, { atSt with
    places := atSt.places.kept (by keeps_places), runs := hRunsP, inv := hInvUni'
    noStale4 := atSt.noStale4.imp id (fun hns e hm hv4 => by
      rw [hRedir']; exact hns e (hRoutesEq ▸ hm) hv4)
    clean6 := atSt.clean6.of_same_routes hRoutesEq
    lt1280NoV6 := fun hLt => by rw [hSix']; exact atSt.lt1280NoV6 hLt
    v6_entries := by show ReasmV6Inv _ qSh'.reasm; rw [hreasm', hShapeA]; exact atSt.v6_entries
    kept := hKept'
    control := atSt.control.after more
    left := atSt.left.append (by simp)
    noRedirect := atSt.noRedirect_after hRedir'.trans
    hops := atSt.hops_after more
    errors := atSt.errors_after
    now_eq := by
      rw [show l ++ [eva, evp] = (l ++ [eva]) ++ [evp] by simp, IpLayerTop.latest_append,
        IpLayerTop.latest_append, latest_singleton_some _ _ eff.val rfl,
        latest_singleton_some _ _ eff.val rfl, ← atSt.now_eq, hnow']; omega
    aged := by show qSh'.aged = s'.host.now.val; rw [haged', hShapeA, hnow'] }⟩,
    htail.append (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp [eva, evp, IpEvQuiet])⟩, hAt,
    ipNativeRouted_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.shadowRouted.sound k r0 hm)
      hRunsInit' hInvSh'.heldNone (hInvSh'.owedFits hMtu) hAt⟩

theorem ipNativeUnifiedRel_call_pathTooBig
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (t : fictionet_interface_datagrams.TooBig)
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, Ip.path_too_big (ipMem R MB) s now t = ok s' ∧
      s'.host.six = s.host.six ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es)
        (h ++ [.above (.call (.pathTooBig t)), .up (.answer .taken)]) ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨s', es, hcall, hsix, hrel, hAt, hOn⟩ := ipNativeUnifiedRel_call_pathTooBig_quiet now t ⟨rel, .refl⟩
  exact ⟨s', es, hcall, hsix, hrel.1, hAt, hOn⟩

theorem ipNativeUnifiedRel_call_spec_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l₀ l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (q : RfcFormIpReading.IpCall)
    (rel : IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h)
    (adm : (StackIpLessons.ipApi (ipMem R MB)).admits s q) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ a s' es, (StackIpLessons.ipApi (ipMem R MB)).call s now q = ok (a, s') ∧
      IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ es)
        (h ++ [.above (.call q), .up (.answer a)]) ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) := by
  cases q with
  | maxSizes query =>
    obtain ⟨ans, es, hcall, hrel', hAt, hOn⟩ := ipNativeUnifiedRel_call_maxSizes_quiet now query rel
    exact ⟨.sizes ans, s, es, by simp [StackIpLessons.ipApi, IpLayerTop.ipTransportApi, hcall],
      hrel', hAt, hOn⟩
  | pathTooBig report =>
    obtain ⟨s', es, hcall, _, hrel', hAt, hOn⟩ := ipNativeUnifiedRel_call_pathTooBig_quiet now report rel
    exact ⟨.taken, s', es, by simp [StackIpLessons.ipApi, IpLayerTop.ipTransportApi, hcall],
      hrel', hAt, hOn⟩
  | acquiring _ | loopback _ | reassemblyTimeout _ | anyIp _ | gateway4 _ _ => exact False.elim adm

theorem ipNativeUnifiedRel_call_spec
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (q : RfcFormIpReading.IpCall)
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (adm : (StackIpLessons.ipApi (ipMem R MB)).admits s q) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ a s' es, (StackIpLessons.ipApi (ipMem R MB)).call s now q = ok (a, s') ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es)
        (h ++ [.above (.call q), .up (.answer a)]) ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨a, s', es, hcall, hrel', hAt, hOn⟩ := ipNativeUnifiedRel_call_spec_quiet now q ⟨rel, .refl⟩ adm
  exact ⟨a, s', es, hcall, hrel'.1, hAt, hOn⟩

end UnifiedIpCoreOps

#print axioms ipNativeUnifiedRel_call_maxSizes
#print axioms ipNativeUnifiedRel_call_pathTooBig
#print axioms ipNativeUnifiedRel_call_spec

end StackGlue.Poll
