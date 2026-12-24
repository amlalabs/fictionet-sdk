import StackProofs.Top.Glue.PollNativeUnifiedIpRel
import StackProofs.Top.Glue.PollNativeRoutedLiftOps
import StackProofs.Top.Glue.PollNativeRoutedLiftPreparedOps
import StackProofs.Top.Glue.PollEntryIpNativeCapOps
import StackProofs.Top.Glue.PollNetTraceStepQuietIpCore

/-! Native acquisition and polling control on the unified routed relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerV4 IpLayerV6 IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerSix IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section UnifiedIpCoreOps

variable {R MB : Usize}

/-- `Ip.set_acquiring4` preserves `IpNativeUnifiedRel`. -/
theorem IpNativeUnifiedRel.set_acquiring4_step
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) (enabled : Bool) :
    ∃ s', Ip.set_acquiring4 (ipMem R MB) s enabled = ok s' ∧
      s'.host.six = s.host.six ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s'
        (l ++ [.evolved (.normal (.setAcquiring4 enabled))])
        (h ++ [.above (.call (.acquiring enabled))]) := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  let s' : StackDriven.IpState R MB :=
    { s with host := { s.host with acquiring4 := if enabled then .OnLink else .No } }
  have hSet : Ip.set_acquiring4 (ipMem R MB) s enabled = ok s' := by
    unfold Ip.set_acquiring4; cases enabled <;> rfl
  let q' : Whole.State := { st.q with acquiring4 := enabled }
  have hRuns' := atSt.snoc_normal (q' := q') (ev := .setAcquiring4 enabled) rfl (by simp [Whole.Ev.Reconfig])
  have hRunsInit' : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀
      (l ++ [.evolved (.normal (.setAcquiring4 enabled))]) { st with q := q' } :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
      hRuns'
  have hInvSh' : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 (withShadowSix s' e6)
      { withShadowQSix st.q s.host.six e6 with acquiring4 := enabled } :=
    { atSt.inv.shadowRouted with
      pmax := atSt.inv.shadowRouted.pmax.frame rfl rfl rfl
      routeCache := ⟨atSt.inv.shadowRouted.routeCache.last4_empty, atSt.inv.shadowRouted.routeCache.last6_valid⟩
      acquiring4 := by cases enabled <;> rfl }
  have hInv' : IpNativeUnifiedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q' :=
    atSt.inv.of_shadowStep (s' := s') (qSh' := { withShadowQSix st.q s.host.six e6 with acquiring4 := enabled })
      rfl rfl rfl hInvSh'
  let event : IpNativeRoutedEv := .evolved (.normal (.setAcquiring4 enabled))
  have hB : ipNativeRoutedBelow c₀ event = [] := rfl
  have hA : ipNativeRoutedAbove c₀ event = [.setAcquiring4 enabled] := rfl
  have hU : ipNativeRoutedUp c₀ event = [] := rfl
  have hD : ipNativeRoutedDown c₀ event = [] := rfl
  have actualAbove : tookAbove RfcFormIpReading.ipReading ([] ++ h)
      [.above (.call (.acquiring enabled))] = [.setAcquiring4 enabled] := rfl
  have hKept' : Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      (l ++ [event])
      (h ++ [.above (.call (.acquiring enabled))]) := by
    refine ⟨⟨_, hRunsInit'⟩, ?_, ?_, ?_, ?_⟩
    · simpa [tookBelow_append, tookBelow, ipNativeRoutedRfc, Machines.Rfc.ofSteps,
        hB, List.flatMap_append] using atSt.kept.below
    · change (l ++ [event]).flatMap (ipNativeRoutedAbove c₀) =
        tookAbove RfcFormIpReading.ipReading [] (h ++ [.above (.call (.acquiring enabled))])
      rw [List.flatMap_append, List.flatMap_singleton, hA, tookAbove_append, actualAbove]
      exact congrArg (· ++ [Whole.FromTransport.setAcquiring4 enabled]) atSt.kept.above
    · simpa [Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil,
        ipNativeRoutedRfc, Machines.Rfc.ofSteps, hU, List.flatMap_append]
        using atSt.kept.up
    · simpa [Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons,
        List.filterMap_nil, ipNativeRoutedRfc, Machines.Rfc.ofSteps, hD, List.flatMap_append] using atSt.kept.down
  exact ⟨s', hSet, rfl, c, e4, e6, r4, r6, { st with q := q' }, { atSt with
    places := atSt.places.kept (by keeps_places), runs := hRuns', inv := hInv'
    kept := hKept'
    control := atSt.control.step (atSt.step_normal (q' := q') (ev := .setAcquiring4 enabled) rfl (by simp [Whole.Ev.Reconfig]))
    left := atSt.left.append (by simp)
    errors := atSt.errors_after
    now_eq := by
      show s.host.now.val = _
      rw [atSt.now_eq, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero] }⟩

theorem ipNativeUnifiedRel_acquireStep
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop) :
    IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        Ip.set_acquiring4 (ipMem R MB) ip (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) active => acquiringEnabled link.medium active)
      (fun active => IpNativeRoutedEv.evolved (.normal (.setAcquiring4 active)))
      RfcFormIpReading.IpCall.acquiring
      (IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) := by
  intro link ip g h active rel
  obtain ⟨s', hSet, _, hRel'⟩ := rel.set_acquiring4_step (acquiringEnabled link.medium active)
  exact ⟨s', hSet, hRel'⟩

theorem ipNativeUnifiedRel_pull_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l₀ l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (rel : IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ p s' es, (ipTakes R MB).pull s now = ok (p, s') ∧
      IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ es) (h ++ Machines.Calls.pulled p) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      ∀ x, p = .Up x → ∀ why, RfcFormIpReading.ipBackUp why x →
        ∃ s'' es', (ipTakes R MB).refused s' now why = ok s'' ∧
          IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s'' (l ++ es ++ es')
            (h ++ [.up (.record x), .above (.refusal why)]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) :=
  ⟨.Nothing, s, [], pull_spec (ipMem R MB) s now,
    (by simpa [Machines.Calls.pulled] using rel), (fun _ hx => by cases hx),
    (fun hrec => by simpa using hrec), (fun _ hp => by cases hp)⟩

theorem ipNativeUnifiedRel_pull_spec
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ p s' es, (ipTakes R MB).pull s now = ok (p, s') ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) (h ++ Machines.Calls.pulled p) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      ∀ x, p = .Up x → ∀ why, RfcFormIpReading.ipBackUp why x →
        ∃ s'' es', (ipTakes R MB).refused s' now why = ok s'' ∧
          IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s'' (l ++ es ++ es')
            (h ++ [.up (.record x), .above (.refusal why)]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) :=
  ⟨.Nothing, s, [], pull_spec (ipMem R MB) s now,
    (by simpa [Machines.Calls.pulled] using rel), (fun _ hx => by cases hx),
    (fun hrec => by simpa using hrec), (fun _ hp => by cases hp)⟩

theorem ipNativeUnifiedRel_unblocked_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l₀ l : List IpNativeRoutedEv} {h : List IpEv}
    (rel : IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h) :
    ∃ s', (ipTakes R MB).LayerInst.unblocked s = ok s' ∧
      s'.host.six = s.host.six ∧
      IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' l h := by
  obtain ⟨⟨c, e4, e6, r4, r6, st, atSt⟩, htail⟩ := rel
  exact ⟨_, IpEffect.ip_unblocked_effect (ipMem R MB) s, rfl,
    ⟨c, e4, e6, r4, r6, st, { atSt with inv := atSt.inv.with_retry core.num.U64.MAX none }⟩, htail⟩

theorem ipNativeUnifiedRel_unblocked_spec
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    ∃ s', (ipTakes R MB).LayerInst.unblocked s = ok s' ∧
      s'.host.six = s.host.six ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' l h := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  exact ⟨_, IpEffect.ip_unblocked_effect (ipMem R MB) s, rfl,
    c, e4, e6, r4, r6, st, { atSt with inv := atSt.inv.with_retry core.num.U64.MAX none }⟩

/-- IP's wake comes before `t`, or IP finishes its log from `t` on by events that are no call and
that nothing asks for. -/
theorem ipNativeUnifiedRel_wake_or_finishes
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ w, (ipTakes R MB).LayerInst.wake s = ok w ∧
      ((∃ ext, r.Finished (l ++ ext)) → ∀ t, (w.val ≠ U64.max ∧ w.val < t) ∨
        ∃ ext, (∀ e ∈ ext, r.Own e ∧ e.finishes = true) ∧ r.From t ext ∧ r.Finished (l ++ ext)) := by
  intro r
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  obtain ⟨w, hw_ok, hrun⟩ := IpEffect.ip_wake_effect (ipMem R MB) s
    (let ⟨o, read, _⟩ := front_spec (ipMem R MB) s.host.icmp st.q.owed atSt.inv.shadowRouted.owed; ⟨o, read⟩)
  refine ⟨w, hw_ok, fun ⟨ext0, _, hlogFin0⟩ t => ?_⟩
  have hlog : RoutedOnTimeLog c₀ e4₀ g4 g6 six₀ l := fun pre e post st' tx heq hpre htx =>
    hlogFin0 pre e (post ++ ext0) st' tx (by simp [heq, List.append_assoc]) hpre htx
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  by_cases hov : st.q.Overdue t
  · obtain ⟨k, r0, hm, _, hlt⟩ := hov
    obtain ⟨hle, hlt_max⟩ := ipNativeEvolvedInv_earliest_le_first_timeout atSt.inv.shadowRouted.toEvolvedCleared (k, r0) hm
    change s.reasm.earliest.val ≤ r0.deadline at hle
    change s.reasm.earliest.val < U64.max at hlt_max
    have hwe := hrun.le_earliest
    exact Or.inl ⟨fun h => by omega, by omega⟩
  · exact Or.inr (ipNativeRouted_finishes_of_not_overdue atSt.runsInit hlog
      atSt.inv.shadowRouted.heldNone
      (fun f hf => by rw [← hMtu]; exact atSt.inv.shadowRouted.owedWire f hf) t hov)

theorem ipNativeUnifiedRel_wake_spec
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ w, (ipTakes R MB).LayerInst.wake s = ok w ∧
      (r.Recoverable l (r.latest l) → ∀ t, ¬ r.Recoverable l t → w.val ≠ U64.max ∧ w.val < t) := by
  obtain ⟨w, run, before⟩ := ipNativeUnifiedRel_wake_or_finishes rel
  refine ⟨w, run, fun ⟨ext0, _, _, finished⟩ t late => ?_⟩
  rcases before ⟨ext0, finished⟩ t with early | ⟨ext, own, from_, done⟩
  · exact early
  · exact absurd ⟨ext, fun e inside => (own e inside).1, from_, done⟩ late

/-- IP's wake comes before each deadline of what IP was asked: `asked` marks the events that a
setting of the program makes and no rule does, and a log that only such an event could still
finish from `t` on has a deadline before `t`. -/
theorem ipNativeUnifiedRel_wake_before_duties
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    (asked : IpNativeRoutedEv → Bool) (own_ : ∀ e, e.finishes = true → asked e = false)
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    let byDuty := fun t => ∃ ext, (∀ e ∈ ext, r.Own e ∧ asked e = false) ∧ r.From t ext ∧
      r.Finished (l ++ ext)
    ∃ w, (ipTakes R MB).LayerInst.wake s = ok w ∧
      ∀ t, byDuty (r.latest l) → ¬ byDuty t → w.val ≠ U64.max ∧ w.val < t := by
  obtain ⟨w, run, before⟩ := ipNativeUnifiedRel_wake_or_finishes rel
  refine ⟨w, run, fun t ⟨ext0, _, _, finished⟩ late => ?_⟩
  rcases before ⟨ext0, finished⟩ t with early | ⟨ext, own, from_, done⟩
  · exact early
  · exact absurd ⟨ext, fun e inside => ⟨(own e inside).1, own_ e (own e inside).2⟩, from_, done⟩ late

theorem ipNativeUnifiedRel_prepared_deferred_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l₀ l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (rel : IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, (ipTakes R MB).LayerInst.deferred s now = ok s' ∧
      s'.host.six = s.host.six ∧
      IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ es) h ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨⟨c, e4, e6, r4, r6, st, atSt⟩, htail⟩ := rel
  obtain ⟨tick, run, _⟩ := IpEffect.ip_deferred_effect (ipMem R MB) s now
  exact ⟨_, [], run, rfl,
    by rw [List.append_nil]; exact ⟨⟨c, e4, e6, r4, r6, st, { atSt with inv := atSt.inv.with_deferred tick }⟩, htail⟩,
    (fun _ hm => by cases hm), (fun hrec => by simpa using hrec)⟩

theorem ipNativeUnifiedRel_prepared_deferred
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, (ipTakes R MB).LayerInst.deferred s now = ok s' ∧
      s'.host.six = s.host.six ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  obtain ⟨tick, run, _⟩ := IpEffect.ip_deferred_effect (ipMem R MB) s now
  exact ⟨_, [], run, rfl,
    by rw [List.append_nil]; exact ⟨c, e4, e6, r4, r6, st, { atSt with inv := atSt.inv.with_deferred tick }⟩,
    (fun _ hm => by cases hm), (fun hrec => by simpa using hrec)⟩

end UnifiedIpCoreOps

#print axioms IpNativeUnifiedRel.set_acquiring4_step
#print axioms ipNativeUnifiedRel_pull_spec
#print axioms ipNativeUnifiedRel_wake_spec
#print axioms ipNativeUnifiedRel_wake_before_duties
#print axioms ipNativeUnifiedRel_prepared_deferred

end StackGlue.Poll
