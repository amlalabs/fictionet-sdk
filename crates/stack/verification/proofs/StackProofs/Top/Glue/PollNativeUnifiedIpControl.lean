import IpLayer.Top.Settings.Switches
import IpLayer.Top.Settings.Waits
import StackProofs.Top.Glue.PollIpCallsLog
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

/-- **`Ip::set_acquiring4`** is one event of the log. -/
theorem IpNativeUnifiedRel.set_acquiring4_step
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) (enabled : Bool) :
    ∃ s', Ip.set_acquiring4 (ipMem im) s enabled = ok s' ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s'
        (l ++ [.evolved (.normal (.setAcquiring4 enabled))])
        (h ++ [.above (.call (.acquiring enabled))]) := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel
  obtain ⟨_, _, here, counted⟩ := atSt.calls
  obtain ⟨s', ran, steps, after⟩ := here.set_acquiring4 enabled
  have run := steps.mono And.left
  exact ⟨s', ran, _, _, _, _, _, _, atSt.goes_quietly here counted after run ⟨rfl, rfl, .nil, .nil⟩
    (atSt.untimed (latest_singleton_none _ _ rfl)) (atSt.control.after run.runs) (atSt.passed.append (by simp))⟩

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

/-- The layer below may take what it put off, and nothing goes on the log. -/
theorem IpNativeUnifiedRel.unblocked
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    ∃ s', (ipTakes im).LayerInst.unblocked s = ok s' ∧ IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' l h := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel
  obtain ⟨_, _, here, counted⟩ := atSt.calls
  obtain ⟨s', ran, after⟩ := here.unblocked
  exact ⟨s', ran, _, _, _, _, _, _, atSt.stays here counted after⟩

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

/-- The layer below made progress, and nothing goes on the log. -/
theorem IpNativeUnifiedRel.lower_progress
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    ∃ s', (ipTakes im).LayerInst.lower_progress s = ok s' ∧ IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' l h := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel
  obtain ⟨_, _, here, counted⟩ := atSt.calls
  obtain ⟨s', ran, after⟩ := here.lower_progress
  exact ⟨s', ran, _, _, _, _, _, _, atSt.stays here counted after⟩

/-- The layer below tells IP to wait, and nothing goes on the log. -/
theorem IpNativeUnifiedRel.deferred
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) (now : U64) :
    ∃ s', (ipTakes im).LayerInst.deferred s now = ok s' ∧ IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' l h := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel
  obtain ⟨_, _, here, counted⟩ := atSt.calls
  obtain ⟨s', ran, after⟩ := here.deferred now
  exact ⟨s', ran, _, _, _, _, _, _, atSt.stays here counted after⟩

end UnifiedIpCoreOps

end StackGlue.Poll
