import StackProofs.Top.Glue.PollEntryIpNativeStepSettings
import StackProofs.Top.Glue.PollNativeRoutedLiftBase
import IpLayer.Top.Runs.Finish
import StackProofs.Top.Glue.PollEntryIpOpenedRuns

/-! Runs of IP's rules (`ipNativeRoutedRfc`), beside `IpLayer.Top.Runs`: what an event with a time
of its own keeps, where an open reassembly comes from, that a run of the older relation is one of
these, and `ipNativeRouted_onTime_of_runs`, by which the events of one call miss no deadline. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedRunTheory

open scoped Classical

variable {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}

/-- A run of the older relation in which no event ends an IPv4 reassembly is one
of the routed relation. -/
theorem ipNativeEvolvedRuns_toRouted {ctor : Whole.State → Prop} {l : List IpEvolvedEv}
    {st : IpEvolvedState}
    (h : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) l st)
    (other : ∀ e ∈ l, e.endsReasm4 = false) :
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
      (l.map IpNativeRoutedEv.evolved) st := by
  induction h with
  | nil hi => exact .nil hi
  | snoc _ hs ih =>
    rw [List.map_append, List.map_singleton]
    exact .snoc (ih fun e inside => other e (List.mem_append_left _ inside))
      ⟨hs, IpEvolvedEv.noEnd4 (other _ (List.mem_append_right _ (List.mem_singleton_self _)))⟩

/-- An event with a time of its own leaves every setting as it was. -/
theorem ipNativeRoutedStep_keeps_settings {st st' : IpEvolvedState} {e : IpNativeRoutedEv} {t : Nat}
    (timed : ipNativeRoutedTime c₀ e = some t) (hs : IpNativeRoutedStep c₀ st e st') :
    st'.SameSettings st := by
  cases e with
  | evolved ev =>
    obtain ⟨a, b, c, d, e, f, g⟩ := ipEvolvedStep_keeps_settings timed hs.1
    exact ⟨a, b, c, d, e, f, g⟩
  | orderedExpire4 _ _ _ => obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | routedRedirect4 _ k =>
    cases k with
    | none => obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hs
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A reassembly open after an event was open before it with the same first clock, or began
at the event's own time. -/
theorem ipNativeRoutedStep_opened {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
    (hs : IpNativeRoutedStep c₀ st e st') {k : Key} {r : Reassembly} (hm : (k, r) ∈ st'.q.reasm) :
    (∃ old, (k, old) ∈ st.q.reasm ∧ old.first = r.first ∧ (old = r ∨ st.q.held = none)) ∨
      ipNativeRoutedTime c₀ e = some r.first := by
  cases e with
  | evolved ev => exact ipEvolvedStep_opened hs.1 hm
  | orderedExpire4 _ _ _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; exact .inl ⟨r, (List.mem_filter.mp hm).1, rfl, .inl rfl⟩
  | routedRedirect4 _ k0 _ _ _ _ =>
    cases k0 with
    | none => obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := hs; exact .inl ⟨r, hm, rfl, .inl rfl⟩
    | some _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hs
      exact .inl ⟨r, (List.mem_filter.mp hm).1, rfl, .inl rfl⟩

theorem ipNativeRouted_overdue_mono {st st' : IpEvolvedState} {e : IpNativeRoutedEv} {t : Nat}
    (hs : IpNativeRoutedStep c₀ st e st')
    (ht : ipNativeRoutedTime c₀ e = none ∨ ipNativeRoutedTime c₀ e = some t) :
    st'.q.Overdue t → st.q.Overdue t := by
  intro hov
  cases e with
  | evolved ev => exact ipNativeEvolved_overdue_mono hs.1 ht hov
  | orderedExpire4 _ _ _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hs
    obtain ⟨k, r, hm, hu, hl⟩ := hov
    exact ⟨k, r, (List.mem_filter.mp hm).1, hu, hl⟩
  | routedRedirect4 _ k0 _ _ _ _ =>
    cases k0 with
    | none => obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := hs; exact hov
    | some _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hs
      obtain ⟨k, r, hm, hu, hl⟩ := hov
      exact ⟨k, r, (List.mem_filter.mp hm).1, hu, hl⟩

theorem ipNativeRouted_step_keeps_entry {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
    {k : Key} {r : Reassembly} {t : Nat}
    (hinv : IpLayerRuns.SpecInv st.q) (hs : IpNativeRoutedStep c₀ st e st')
    (hmem : (k, r) ∈ st.q.reasm) (hun : ¬ ∃ n z, Finished r n z) (hsound : IpLayerRuns.Sound r)
    (hlate : r.deadline < t)
    (hfrom : ∀ te, ipNativeRoutedTime c₀ e = some te → t ≤ te)
    (hnot : ∀ te, ipNativeRoutedTime c₀ e = some te → ¬ st.q.Overdue te) :
    (k, r) ∈ st'.q.reasm := by
  have untimed : ipNativeRoutedTime c₀ e = none := by
    cases time : ipNativeRoutedTime c₀ e with
    | none => rfl
    | some te => exact absurd ⟨k, r, hmem, hun, lt_of_lt_of_le hlate (hfrom te time)⟩ (hnot te time)
  cases e with
  | evolved ev => exact ipEvolvedStep_untimed_keeps hinv hs.1 hmem hun hsound untimed
  | orderedExpire4 _ _ _ => cases untimed
  | routedRedirect4 => cases untimed

/-- A log with an overdue datagram cannot be finished: only the timer ends the reassembly, and its time is over. -/
theorem ipNativeRouted_overdue_not_recoverable {l : List IpNativeRoutedEv} {st0 : IpEvolvedState} {t : Nat}
    (hrun0 : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st0)
    (hsound0 : ∀ k r, (k, r) ∈ st0.q.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (over : st0.q.Overdue t) : ¬ (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Recoverable l t := by
  intro ⟨ext0, _, hfrom0, ⟨⟨stf, hfinRun0, _, hreFin0, _⟩, hlogFin0⟩⟩
  obtain ⟨k, r, hm, hu, hlate⟩ := over
  have hkeep : ∀ ex : List IpNativeRoutedEv, (∃ rest, ext0 = ex ++ rest) →
      ∀ st', IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ ex) st' → (k, r) ∈ st'.q.reasm := by
    intro ex
    induction ex using List.reverseRecOn with
    | nil =>
      intro _ st' h'; rw [List.append_nil] at h'
      exact (ipNativeRoutedRuns_det hrun0 h').2.2.2.2.1 ▸ hm
    | append_singleton ex0 e ih =>
      intro ⟨rest, hext⟩ st' h'; rw [← List.append_assoc] at h'
      obtain ⟨st1, h1, hs1⟩ := ipNativeRoutedRuns_snoc_inv h'
      have hk1 := ih ⟨e :: rest, by rw [hext]; simp⟩ st1 h1
      exact ipNativeRouted_step_keeps_entry (ipNativeRoutedRuns_specInv h1) hs1 hk1 hu
        (hsound0 k r hm hu) hlate (fun te hte => hfrom0 e (by rw [hext]; simp) te hte)
        (fun te hte => hlogFin0 (l ++ ex0) e rest st1 te (by rw [hext]; simp [List.append_assoc]) h1 hte)
  have := hkeep ext0 ⟨[], by simp⟩ stf hfinRun0
  rw [hreFin0] at this; cases this

/-- Complete `OnTime` bridge for `ipNativeRoutedRfc`. -/
theorem ipNativeRouted_onTime_of_runs {l es : List IpNativeRoutedEv} {st0 st : IpEvolvedState} {t : Nat}
    (hrun0 : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st0)
    (hsound0 : ∀ k r, (k, r) ∈ st0.q.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (hrun : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) st)
    (hheld : st.q.held = none)
    (howed : ∀ f ∈ st.q.owed, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0)
    (hat : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t es) :
    OnTime (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) l es t t := by
  intro hrec0
  obtain ⟨ext0, _, _, ⟨_, hlogFin0⟩⟩ := id hrec0
  have hlog0 : RoutedOnTimeLog c₀ e4₀ g4 g6 six₀ l := fun pre e post st' tx heq hpre htx =>
    hlogFin0 pre e (post ++ ext0) st' tx (by simp [heq, List.append_assoc]) hpre htx
  have hno0 : ¬ st0.q.Overdue t := fun over => ipNativeRouted_overdue_not_recoverable hrun0 hsound0 over hrec0
  have hExt : ∀ (es' : List IpNativeRoutedEv) (st' : IpEvolvedState),
      IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ es') st' →
      (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t es' →
      RoutedOnTimeLog c₀ e4₀ g4 g6 six₀ (l ++ es') ∧ ¬ st'.q.Overdue t := by
    intro es'
    induction es' using List.reverseRecOn with
    | nil =>
      intro st' h' _; rw [List.append_nil] at h' ⊢
      exact ⟨hlog0, fun hov => hno0 (ipNativeRouted_overdue_runs h' hrun0 hov)⟩
    | append_singleton es1 e ih =>
      intro st' h' hat'; rw [← List.append_assoc] at h'
      obtain ⟨st1, h1, hs1⟩ := ipNativeRoutedRuns_snoc_inv h'
      obtain ⟨hlog1, hno1⟩ := ih st1 h1 (fun x hx => hat' x (List.mem_append_left _ hx))
      have heAt : ipNativeRoutedTime c₀ e = none ∨ ipNativeRoutedTime c₀ e = some t := by
        cases hte : ipNativeRoutedTime c₀ e with
        | none => exact Or.inl rfl
        | some te => exact Or.inr (congrArg some (hat' e (List.mem_append_right _ (by simp)) te hte))
      refine ⟨by rw [← List.append_assoc]; exact ipNativeRouted_onTimeLog_snoc hlog1 h1 (fun te hte => by
        rcases heAt with hn | hs
        · rw [hn] at hte; cases hte
        · rw [hs, Option.some.injEq] at hte; subst hte; exact hno1),
        fun hov => hno1 (ipNativeRouted_overdue_mono hs1 heAt hov)⟩
  obtain ⟨hlog, hno⟩ := hExt es st hrun hat
  exact ipNativeRouted_recoverable_of_not_overdue hrun hlog hheld howed t hno

/-- The events of one call at `at_` that leave the open reassemblies as they were miss no deadline
at `at_`, nor at any time after it: what was not overdue before them is not overdue after them. -/
theorem ipNativeRouted_onTime_from_of_runs {l es : List IpNativeRoutedEv} {st0 st : IpEvolvedState} {at_ : Nat}
    (hrun0 : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st0)
    (hsound0 : ∀ k r, (k, r) ∈ st0.q.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (hrun : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) st)
    (hheld : st.q.held = none)
    (howed : ∀ f ∈ st.q.owed, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0)
    (hat : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At at_ es)
    (kept : st.q.reasm = st0.q.reasm) {t : Nat} (later : at_ ≤ t) :
    OnTime (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) l es t t := by
  intro finishable
  have settled : ¬ st.q.Overdue t := fun over =>
    ipNativeRouted_overdue_not_recoverable hrun0 hsound0
      (by unfold Whole.State.Overdue at over ⊢; rwa [kept] at over) finishable
  obtain ⟨ext, _, _, ⟨_, onLog⟩⟩ :=
    ipNativeRouted_onTime_of_runs hrun0 hsound0 hrun hheld howed hat (finishable.mono later)
  exact ipNativeRouted_recoverable_of_not_overdue hrun
    (fun pre e post st' tx eq before time =>
      onLog pre e (post ++ ext) st' tx (by simp [eq, List.append_assoc]) before time)
    hheld howed t settled

end RoutedRunTheory

#print axioms ipNativeEvolvedRuns_toRouted
#print axioms ipNativeRouted_overdue_mono
#print axioms ipNativeRouted_overdue_not_recoverable
#print axioms ipNativeRouted_onTime_of_runs
#print axioms ipNativeRouted_onTime_from_of_runs

end StackGlue.Poll
