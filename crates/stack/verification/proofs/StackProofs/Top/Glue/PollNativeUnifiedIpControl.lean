import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalHistory
import StackProofs.Top.Glue.PollNativeUnifiedIpRel
import StackProofs.Top.Glue.PollNativeUnifiedIpWakeReassembly
import StackProofs.Top.Glue.PollNativeRoutedLiftOps
import StackProofs.Top.Glue.PollEntryIpConfigNative
import StackProofs.Top.Glue.PollEntryIpNativePrepareV4Send
import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import StackProofs.Top.Glue.PollNativeReasmSweep
import StackProofs.Top.Glue.PollNativeRoutedLiftHeaderInv
import StackProofs.Top.Glue.PollNetTraceStepQuietIpCore

/-! Native acquisition and polling control on the unified routed relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerV4 IpLayerV6 IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerSix IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {apart : Prop}

section UnifiedIpCoreOps

variable {im : IpMemory}

/-- `Ip.set_acquiring4` preserves `IpNativeUnifiedRel`. -/
theorem IpNativeUnifiedRel.set_acquiring4_step
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) (enabled : Bool) :
    ∃ s', Ip.set_acquiring4 (ipMem im) s enabled = ok s' ∧
      s'.host.six = s.host.six ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s'
        (l ++ [.evolved (.normal (.setAcquiring4 enabled))])
        (h ++ [.above (.call (.acquiring enabled))]) := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  let s' : StackDriven.IpState im :=
    { s with host := { s.host with acquiring4 := if enabled then .OnLink else .No } }
  have hSet : Ip.set_acquiring4 (ipMem im) s enabled = ok s' := by
    unfold Ip.set_acquiring4; cases enabled <;> rfl
  let q' : Whole.State := { st.q with acquiring4 := enabled }
  have hInv' : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q' :=
    { atSt.inv with
      pmax := atSt.inv.pmax.frame rfl rfl rfl
      routeCache := ⟨atSt.inv.routeCache.last4_empty, atSt.inv.routeCache.last6_valid⟩
      acquiring4 := by cases enabled <;> rfl }
  have ids := CountedRun.one (c₀ := c₀) (i' := IpLayerId4.hostIds s'.host)
    (atSt.step_normal (q' := q') (ev := .setAcquiring4 enabled) rfl (by simp [Whole.Ev.Reconfig])) (.still rfl)
  exact ⟨s', hSet, rfl, c, e4, e6, r4, r6, _, atSt.of_unjudged_suffix (xs := [.above (.call (.acquiring enabled))]) ids
    (atSt.hops_after ids.runs) hInv' (by same_settled) rfl rfl rfl atSt.v6_entries
    (by
      show s.host.now.val = _
      rw [atSt.now_eq, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero])
    atSt.aged rfl rfl .nil .nil⟩

theorem ipNativeUnifiedRel_pull_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l₀ l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (rel : IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ p s' es, (ipTakes im).pull s now = ok (p, s') ∧
      IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ es) (h ++ Machines.Calls.pulled p) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      ∀ x, p = .Up x → ∀ why, RfcFormIpReading.ipBackUp why x →
        ∃ s'' es', (ipTakes im).refused s' now why = ok s'' ∧
          IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s'' (l ++ es ++ es')
            (h ++ [.up (.record x), .above (.refusal why)]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) :=
  ⟨.Nothing, s, [], pull_spec (ipMem im) s now,
    (by simpa [Machines.Calls.pulled] using rel), (fun _ hx => by cases hx),
    (fun hrec => by simpa using hrec), (fun _ hp => by cases hp)⟩

theorem ipNativeUnifiedRel_pull_spec
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ p s' es, (ipTakes im).pull s now = ok (p, s') ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) (h ++ Machines.Calls.pulled p) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      ∀ x, p = .Up x → ∀ why, RfcFormIpReading.ipBackUp why x →
        ∃ s'' es', (ipTakes im).refused s' now why = ok s'' ∧
          IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s'' (l ++ es ++ es')
            (h ++ [.up (.record x), .above (.refusal why)]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) :=
  ⟨.Nothing, s, [], pull_spec (ipMem im) s now,
    (by simpa [Machines.Calls.pulled] using rel), (fun _ hx => by cases hx),
    (fun hrec => by simpa using hrec), (fun _ hp => by cases hp)⟩

theorem ipNativeUnifiedRel_unblocked_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l₀ l : List IpNativeRoutedEv} {h : List IpEv}
    (rel : IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h) :
    ∃ s', (ipTakes im).LayerInst.unblocked s = ok s' ∧
      s'.host.six = s.host.six ∧
      IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' l h := by
  obtain ⟨⟨c, e4, e6, r4, r6, st, atSt⟩, htail⟩ := rel
  exact ⟨_, IpEffect.ip_unblocked_effect (ipMem im) s, rfl,
    ⟨c, e4, e6, r4, r6, st, { atSt with inv := atSt.inv.with_retry core.num.U64.MAX none }⟩, htail⟩

theorem ipNativeUnifiedRel_unblocked_spec
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    ∃ s', (ipTakes im).LayerInst.unblocked s = ok s' ∧
      s'.host.six = s.host.six ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' l h := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  exact ⟨_, IpEffect.ip_unblocked_effect (ipMem im) s, rfl,
    c, e4, e6, r4, r6, st, { atSt with inv := atSt.inv.with_retry core.num.U64.MAX none }⟩

/-- IP's wake comes before `t`, or IP finishes its log from `t` on by events that are no call and
that nothing asks for. -/
theorem ipNativeUnifiedRel_wake_or_finishes
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ w, (ipTakes im).LayerInst.wake s = ok w ∧
      ((∃ ext, r.Finished (l ++ ext)) → ∀ t, (w.val ≠ U64.max ∧ w.val < t) ∨
        ∃ ext, (∀ e ∈ ext, r.Own e ∧ e.finishes = true) ∧ r.From t ext ∧ r.Finished (l ++ ext)) := by
  intro r
  obtain ⟨w, hw_ok, before⟩ := ipNativeUnifiedRel_wake_by_reassembly rel
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  refine ⟨w, hw_ok, fun ⟨_, finished⟩ t => ?_⟩
  by_cases hov : st.q.Overdue t
  · obtain ⟨k, r0, hm, _, hlt⟩ := hov
    obtain ⟨finite, due⟩ := before st atSt.runsInit k r0 hm
    exact Or.inl ⟨finite, due.trans_lt hlt⟩
  · exact Or.inr (ipNativeRouted_finishes_of_not_overdue atSt.floor atSt.runs (.of_finishes finished)
      atSt.inv.heldNone (atSt.inv.owedFits atSt.mtu_eq_base) atSt.reportsGo t hov)

theorem ipNativeUnifiedRel_wake_spec
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ w, (ipTakes im).LayerInst.wake s = ok w ∧
      (r.Recoverable l (r.latest l) → ∀ t, ¬ r.Recoverable l t → w.val ≠ U64.max ∧ w.val < t) := by
  obtain ⟨w, run, before⟩ := ipNativeUnifiedRel_wake_or_finishes rel
  refine ⟨w, run, fun ⟨ext0, _, _, finished⟩ t late => ?_⟩
  rcases before ⟨ext0, finished⟩ t with early | ⟨ext, own, from_, done⟩
  · exact early
  · exact absurd (ipOwnClock_recoverable.2 ⟨ext, fun e inside => (own e inside).1, from_, done⟩) late

/-- IP's wake comes before each deadline of what IP was asked: `asked` marks the events that a
setting of the program makes and no rule does, and a log that only such an event could still
finish from `t` on has a deadline before `t`. -/
theorem ipNativeUnifiedRel_wake_before_duties
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv}
    (asked : IpNativeRoutedEv → Bool) (own_ : ∀ e, e.finishes = true → asked e = false)
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    let byDuty := fun t => ∃ ext, (∀ e ∈ ext, r.Own e ∧ asked e = false) ∧ r.From t ext ∧
      r.Finished (l ++ ext)
    ∃ w, (ipTakes im).LayerInst.wake s = ok w ∧
      ∀ t, byDuty (r.latest l) → ¬ byDuty t → w.val ≠ U64.max ∧ w.val < t := by
  obtain ⟨w, run, before⟩ := ipNativeUnifiedRel_wake_or_finishes rel
  refine ⟨w, run, fun t ⟨ext0, _, _, finished⟩ late => ?_⟩
  rcases before ⟨ext0, finished⟩ t with early | ⟨ext, own, from_, done⟩
  · exact early
  · exact absurd ⟨ext, fun e inside => ⟨(own e inside).1, own_ e (own e inside).2⟩, from_, done⟩ late

theorem ipNativeUnifiedRel_prepared_deferred_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l₀ l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (rel : IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, (ipTakes im).LayerInst.deferred s now = ok s' ∧
      s'.host.six = s.host.six ∧
      IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ es) h ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨⟨c, e4, e6, r4, r6, st, atSt⟩, htail⟩ := rel
  obtain ⟨tick, run, _⟩ := IpEffect.ip_deferred_effect (ipMem im) s now
  exact ⟨_, [], run, rfl,
    by rw [List.append_nil]; exact ⟨⟨c, e4, e6, r4, r6, st, { atSt with inv := atSt.inv.with_retry tick none }⟩, htail⟩,
    (fun _ hm => by cases hm), (fun hrec => by simpa using hrec)⟩

theorem ipNativeUnifiedRel_prepared_deferred
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, (ipTakes im).LayerInst.deferred s now = ok s' ∧
      s'.host.six = s.host.six ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  obtain ⟨tick, run, _⟩ := IpEffect.ip_deferred_effect (ipMem im) s now
  exact ⟨_, [], run, rfl,
    by rw [List.append_nil]; exact ⟨c, e4, e6, r4, r6, st, { atSt with inv := atSt.inv.with_retry tick none }⟩,
    (fun _ hm => by cases hm), (fun hrec => by simpa using hrec)⟩

end UnifiedIpCoreOps

end StackGlue.Poll
